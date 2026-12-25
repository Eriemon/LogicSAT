//! Digital FST and VCD interchange. Values are stored MSB first.
use crate::rtl::Res;
use fst_reader::{FstFilter, FstHierarchyEntry as Entry, FstReader, FstSignalValue};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufReader, BufWriter, Write};
use wavefst::{FstWriter, GeomEntry, Header, ScopeType, SignalValue, VarDir, VarType};

pub type Values = BTreeMap<String, String>;
#[derive(Default)]
pub struct Trace {
    pub samples: BTreeMap<u64, Values>,
    pub end: u64,
    pub exponent: i8,
}

fn err(e: impl std::fmt::Display) -> String {
    e.to_string()
}

pub fn read(path: &str, scope: &str) -> Res<Trace> {
    let file = File::open(path).map_err(err)?;
    let mut fst = FstReader::open(BufReader::new(file)).map_err(err)?;
    let header = fst.get_header();
    let mut hierarchy = vec![];
    let mut vars = BTreeMap::<usize, Vec<(String, u32)>>::new();
    let mut unique = BTreeSet::new();
    let mut duplicate = false;
    fst.read_hierarchy(|e| match e {
        Entry::Scope { name, .. } => hierarchy.push(name),
        Entry::UpScope => {
            hierarchy.pop();
        }
        Entry::Var {
            name,
            length,
            handle,
            ..
        } if hierarchy.join(".") == scope => {
            let id = name
                .split_ascii_whitespace()
                .next()
                .unwrap_or("")
                .to_owned();
            if !unique.insert(id.clone()) {
                duplicate = true;
            }
            vars.entry(handle.get_index())
                .or_default()
                .push((id, length));
        }
        _ => {}
    })
    .map_err(err)?;
    if duplicate || vars.is_empty() {
        return Err(format!("missing or ambiguous FST scope {scope}"));
    }
    let mut wave = Trace {
        end: header.end_time,
        exponent: header.timescale_exponent,
        ..Trace::default()
    };
    let mut bad = None;
    let filter = FstFilter::filter_signals(
        vars.keys()
            .map(|&id| fst_reader::FstSignalHandle::from_index(id))
            .collect(),
    );
    fst.read_signals(&filter, |t, h, v| {
        if let Some(items) = vars.get(&h.get_index()) {
            let FstSignalValue::String(bytes) = v else {
                return Ok::<(), std::io::Error>(());
            };
            let text = String::from_utf8_lossy(bytes).to_ascii_lowercase();
            for (name, width) in items {
                if text.len() != *width as usize
                    || !text.bytes().all(|b| matches!(b, b'0' | b'1' | b'x' | b'z'))
                {
                    bad = Some(format!("invalid FST vector {name}"));
                } else {
                    wave.samples
                        .entry(t)
                        .or_default()
                        .insert(name.clone(), text.clone());
                }
            }
        }
        Ok(())
    })
    .map_err(err)?;
    if let Some(msg) = bad {
        return Err(msg);
    }
    if wave.samples.is_empty() {
        return Err("empty FST stimulus".into());
    }
    Ok(wave)
}

impl Trace {
    pub fn write_fst(&self, scope: &str, path: &str) -> Res<()> {
        let mut writer = FstWriter::builder(BufWriter::new(File::create(path).map_err(err)?))
            .timescale_exponent(self.exponent)
            .build()
            .map_err(err)?;
        writer
            .begin_scope(ScopeType::VcdModule, scope, None)
            .map_err(err)?;
        let mut ids = BTreeMap::new();
        for (name, data) in self.samples.get(&0).ok_or("missing initial sample")? {
            let h = writer
                .add_variable(
                    VarType::VcdWire,
                    VarDir::Implicit,
                    name,
                    GeomEntry::Fixed(data.len() as _),
                )
                .map_err(err)?;
            ids.insert(name, h);
        }
        writer.end_scope().map_err(err)?;
        writer
            .write_header(Header {
                version: "LogicSAT".into(),
                ..Header::default()
            })
            .map_err(err)?;
        for (&time, row) in &self.samples {
            for (name, value) in row {
                let bits = if value.len() == 1 {
                    SignalValue::Bit(value.as_bytes()[0] as char)
                } else {
                    SignalValue::Vector(std::borrow::Cow::Borrowed(value.as_str()))
                };
                writer.emit_change(time, ids[name], bits).map_err(err)?;
            }
        }
        writer.emit_dump_active(self.end, true).map_err(err)?;
        writer.finish().map_err(err)?.flush().map_err(err)
    }

    pub fn write_vcd(&self, scope: &str, path: &str) -> Res<()> {
        let mut out = BufWriter::new(File::create(path).map_err(err)?);
        let unit = match self.exponent {
            -15 => "fs",
            -12 => "ps",
            -9 => "ns",
            -6 => "us",
            -3 => "ms",
            0 => "s",
            _ => return Err("unsupported VCD time scale".into()),
        };
        writeln!(
            out,
            "$version LogicSAT $end\n$timescale 1{unit} $end\n$scope module {scope} $end"
        )
        .map_err(err)?;
        let mut ids = BTreeMap::new();
        for (i, (name, data)) in self
            .samples
            .get(&0)
            .ok_or("missing initial sample")?
            .iter()
            .enumerate()
        {
            let range = if data.len() > 1 {
                format!(" [{}:0]", data.len() - 1)
            } else {
                String::new()
            };
            writeln!(out, "$var wire {} n{i} {name}{range} $end", data.len()).map_err(err)?;
            ids.insert(name, i);
        }
        writeln!(out, "$upscope $end\n$enddefinitions $end").map_err(err)?;
        for (&t, row) in &self.samples {
            writeln!(out, "#{t}").map_err(err)?;
            for (name, data) in row {
                writeln!(out, "b{data} n{}", ids[name]).map_err(err)?;
            }
        }
        writeln!(out, "#{}", self.end).map_err(err)?;
        out.flush().map_err(err)
    }
}
