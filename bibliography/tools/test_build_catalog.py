"""Regression tests for combining bibliography source records."""

import unittest

from build_catalog import combine
from records import evidence, record


ROSTER = "https://math.washington.edu/news/2023/01/20/2022-graduating-class"


def dissertation(handle, title, author, roster_name):
    url = f"https://hdl.handle.net/{handle}"
    return record(
        f"rw:{handle}", title, [author], 2022, "doctoral-dissertation", "University of Washington",
        [evidence("researchworks", url, "institutional-repository"),
         evidence("uw-math", ROSTER, "degree-roster", program="Mathematics", name_as_listed=roster_name)],
        [url],
    )


def roster_entry(title, author, *, year=2022, program="Mathematics"):
    return record(
        f"degree-roster:{program}:{year}:{author}", title, [author], year,
        "doctoral-dissertation", "University of Washington",
        [evidence("uw-math", ROSTER, "degree-roster", program=program)],
    )


class MathematicsRosterTests(unittest.TestCase):
    def test_merges_roster_alias_into_deposited_dissertation(self):
        for handle, title, author, roster_title, roster_name in (
            ("1773/49079", "Rational Points on Conic Bundles over P¹", "Sam Roven",
             "Rational Points and Weak Approximation on Conic Bundles", "Samuel Roven"),
            ("1773/49400", "Rough Collisions", "Rudzis, Peter Francis",
             "Rough Collisions", "Peter Rudzis"),
        ):
            with self.subTest(author=author):
                deposited = dissertation(handle, title, author, roster_name)
                listed = roster_entry(roster_title, roster_name)
                results = list(combine(([deposited], [listed])))
                self.assertEqual(len(results), 1)
                merged = results[0]

                self.assertEqual(merged["id"], f"rw:{handle}")
                self.assertEqual(merged["title"], title)
                self.assertEqual(merged["authors"], [author])
                self.assertEqual(merged["links"], [f"https://hdl.handle.net/{handle}"])
                self.assertIn(listed["evidence"][0], merged["evidence"])
                if title != roster_title:
                    self.assertIn(roster_title, merged["alternate_titles"])

    def test_roster_alias_requires_matching_year_and_program(self):
        for year, program in ((2021, "Mathematics"), (2022, "Applied Mathematics")):
            with self.subTest(year=year, program=program):
                deposited = dissertation("1773/49079", "Rational Points on Conic Bundles over P¹",
                                         "Sam Roven", "Samuel Roven")
                listed = roster_entry("Rational Points and Weak Approximation on Conic Bundles",
                                      "Samuel Roven", year=year, program=program)
                self.assertEqual(list(combine(([deposited], [listed]))), [deposited, listed])


if __name__ == "__main__":
    unittest.main()
