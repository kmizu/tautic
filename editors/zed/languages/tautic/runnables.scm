((keyword) @_def
  . (identifier) @run
  (#eq? @_def "def")
  (#eq? @run "main")
  (#set! tag tautic-main))
