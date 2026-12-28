"""Exercise the private dataset pipe without touching the dataset."""
from io import BytesIO
import json
import unittest

from test_dataset_json import streamed_records


class StreamedInputs(unittest.TestCase):
    def test_byte_boundaries(self):
        rtl = "// 温度\r\n".encode()
        proof = b"1 2 0\n"
        row = {"formats": {"rtl": "sv", "empty": "v"}, "rtl": len(rtl), "empty": 0,
               "mapping": {"formats": {"proof": "drup"}, "proof": len(proof)}}
        header = json.dumps([row, len(rtl)]).encode() + b"\n"
        data = header + rtl + proof + rtl + b'[{"formats":{}},null]\n'
        first, second = streamed_records(BytesIO(data))
        self.assertEqual(first[0]["rtl"], rtl)
        self.assertEqual(first[0]["empty"], b"")
        self.assertEqual(first[0]["mapping"]["proof"], proof)
        self.assertEqual(first[1], rtl)
        self.assertEqual(second, ({"formats": {}}, None))

    def test_invalid_sizes_and_short_reads(self):
        for size in (-1, True, "2", 3):
            row = {"formats": {"rtl": "v"}, "rtl": size}
            data = json.dumps([row, None]).encode() + b"\nab"
            with self.subTest(size=size), self.assertRaises(ValueError):
                list(streamed_records(BytesIO(data)))
        with self.assertRaises(ValueError):
            list(streamed_records(BytesIO(b'[{"formats":{}},2]\nx')))


if __name__ == "__main__":
    unittest.main()
