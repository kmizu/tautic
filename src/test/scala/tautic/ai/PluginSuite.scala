package tautic.ai

import java.nio.file.{Files, Path}
import munit.FunSuite
import tautic.Main
import tautic.util.Json

class PluginSuite extends FunSuite {
  private val plugin = Path.of("plugins/tautic")
  private def json(path: Path): Json = Json.parse(Files.readString(path)).fold(e => fail(s"$path: $e"), identity)

  test("the three manifests name the plugin and carry the version of the command line") {
    for (tool <- List("claude", "codex", "antigravity")) {
      val manifest = json(plugin.resolve(s".$tool-plugin/plugin.json"))
      assertEquals(manifest.field("name"), Some(Json.Str("tautic")), tool)
      assertEquals(manifest.field("version"), Some(Json.Str(Main.Version)), tool)
    }
  }

  test("every tool starts the same server") {
    val expected = Json.obj("mcpServers" -> Json.obj("tautic" -> Json.obj(
      "command" -> Json.Str("tautic"), "args" -> Json.arr(Json.Str("mcp")))))
    assertEquals(json(plugin.resolve(".mcp.json")), expected)
    assertEquals(json(plugin.resolve("mcp_config.json")), expected)
  }

  test("both marketplaces lead to the plugin") {
    def first(path: String) = json(Path.of(path)).field("plugins").flatMap(_.asArr).flatMap(_.headOption).get
    assertEquals(first(".claude-plugin/marketplace.json").field("source"), Some(Json.Str("./plugins/tautic")))
    assertEquals(first(".agents/plugins/marketplace.json").field("source").flatMap(_.field("path")), Some(Json.Str("./plugins/tautic")))
  }
}
