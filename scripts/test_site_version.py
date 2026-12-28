import unittest

from site_version import ROOT, project_version


class SiteVersionTest(unittest.TestCase):
    def test_reads_the_version_of_the_build(self):
        self.assertEqual(project_version('x\nversion = "1.2.3-RC1"\nedition = "2024"\n'), "1.2.3-RC1")

    def test_rejects_a_build_without_a_version(self):
        with self.assertRaises(SystemExit):
            project_version('edition = "2024"\nx = { version = "1" }\n')

    def test_understands_the_build_of_this_repository(self):
        manifest = (ROOT / "rust/cli/Cargo.toml").read_text(encoding="utf-8")
        self.assertRegex(project_version(manifest), r"^\d+\.\d+\.\d+")


if __name__ == "__main__":
    unittest.main()
