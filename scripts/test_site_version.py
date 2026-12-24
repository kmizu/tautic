import unittest

from site_version import ROOT, project_version


class SiteVersionTest(unittest.TestCase):
    def test_reads_the_version_of_the_build(self):
        self.assertEqual(project_version('x\nThisBuild / version := "1.2.3-RC1"\n'), "1.2.3-RC1")

    def test_rejects_a_build_without_a_version(self):
        with self.assertRaises(SystemExit):
            project_version('ThisBuild / scalaVersion := "3.8.0"\n')

    def test_understands_the_build_of_this_repository(self):
        self.assertRegex(project_version((ROOT / "build.sbt").read_text(encoding="utf-8")), r"^\d+\.\d+\.\d+")

    def test_the_command_line_tool_falls_back_to_the_same_version(self):
        version = project_version((ROOT / "build.sbt").read_text(encoding="utf-8"))
        main = (ROOT / "src/main/scala/tautic/Main.scala").read_text(encoding="utf-8")
        self.assertIn(f'getOrElse("{version}")', main)


if __name__ == "__main__":
    unittest.main()
