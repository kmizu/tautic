package tautic.tooling

import tautic.util.{Diagnostic, Json}

/**
 * CI/CD native output reporters for Tautic verification results:
 * - SARIF 2.1.0 (for GitHub Code Scanning / Pull Request diff annotations)
 * - JUnit XML (for GitHub Actions, GitLab CI, Jenkins, CircleCI test dashboards)
 */
object CiReporters {

  /** Render verification outcomes as a valid SARIF 2.1.0 JSON document. */
  def toSarif(outcomes: List[FileCheckOutcome]): Json = {
    val results = outcomes.flatMap { out =>
      out.diagnostics.map { diag =>
        val uri = out.file.toString.replace('\\', '/')
        val startLine = math.max(1, diag.span.start.line)
        val startCol = math.max(1, diag.span.start.col)
        val endLine = math.max(startLine, diag.span.end.line)
        val endCol = math.max(1, diag.span.end.col)
        val level = diag.severity match {
          case Diagnostic.Severity.Error   => "error"
          case Diagnostic.Severity.Warning => "warning"
          case Diagnostic.Severity.Info    => "note"
        }
        Json.obj(
          "ruleId" -> Json.Str(diag.code),
          "level" -> Json.Str(level),
          "message" -> Json.obj("text" -> Json.Str(diag.message)),
          "locations" -> Json.Arr(
            List(
              Json.obj(
                "physicalLocation" -> Json.obj(
                  "artifactLocation" -> Json.obj("uri" -> Json.Str(uri)),
                  "region" -> Json.obj(
                    "startLine" -> Json.Num(startLine),
                    "startColumn" -> Json.Num(startCol),
                    "endLine" -> Json.Num(endLine),
                    "endColumn" -> Json.Num(endCol)
                  )
                )
              )
            )
          )
        )
      }
    }

    val rules = outcomes
      .flatMap(_.diagnostics.map(_.code))
      .distinct
      .sorted
      .map { code =>
        Json.obj(
          "id" -> Json.Str(code),
          "shortDescription" -> Json.obj("text" -> Json.Str(s"Tautic verification rule $code"))
        )
      }

    Json.obj(
      "$schema" -> Json.Str("https://json.schemastore.org/sarif-2.1.0.json"),
      "version" -> Json.Str("2.1.0"),
      "runs" -> Json.Arr(
        List(
          Json.obj(
            "tool" -> Json.obj(
              "driver" -> Json.obj(
                "name" -> Json.Str("Tautic"),
                "version" -> Json.Str(tautic.Main.Version),
                "informationUri" -> Json.Str("https://tautic-lang.github.io/tautic/"),
                "rules" -> Json.Arr(rules)
              )
            ),
            "results" -> Json.Arr(results)
          )
        )
      )
    )
  }

  /** Render verification outcomes as a standard JUnit XML report. */
  def toJunitXml(suiteName: String, outcomes: List[FileCheckOutcome]): String = {
    val total = outcomes.length
    val failures = outcomes.count(!_.ok)
    val totalSec = outcomes.map(_.elapsedMs).sum / 1000.0
    val sb = new StringBuilder
    sb.append("""<?xml version="1.0" encoding="UTF-8"?>""" + "\n")
    sb.append(f"""<testsuites name="${escapeXml(suiteName)}" tests="$total" failures="$failures" time="$totalSec%.3f">""" + "\n")
    sb.append(f"""  <testsuite name="${escapeXml(suiteName)}" tests="$total" failures="$failures" time="$totalSec%.3f">""" + "\n")
    for (out <- outcomes) {
      val name = out.file.toString.replace('\\', '/')
      val sec = out.elapsedMs / 1000.0
      if (out.ok) {
        sb.append(f"""    <testcase classname="tautic.verify" name="${escapeXml(name)}" time="$sec%.3f"/>""" + "\n")
      } else {
        val code = out.diagnostic.map(_.code).getOrElse("ERR")
        val msg = out.diagnostic.map(_.message).getOrElse("Verification failed")
        sb.append(f"""    <testcase classname="tautic.verify" name="${escapeXml(name)}" time="$sec%.3f">""" + "\n")
        sb.append(s"""      <failure type="${escapeXml(code)}" message="${escapeXml(msg)}">${escapeXml(out.errorLines.mkString("\n"))}</failure>\n""")
        sb.append("    </testcase>\n")
      }
    }
    sb.append("  </testsuite>\n")
    sb.append("</testsuites>\n")
    sb.toString
  }

  private def escapeXml(s: String): String =
    s.replace("&", "&amp;")
      .replace("<", "&lt;")
      .replace(">", "&gt;")
      .replace("\"", "&quot;")
      .replace("'", "&apos;")
}
