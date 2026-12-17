@echo off
setlocal DisableDelayedExpansion
if not defined TAUTIC_STDLIB set "TAUTIC_STDLIB=%~dp0..\stdlib"
java -Dstdout.encoding=UTF-8 -Dstderr.encoding=UTF-8 -cp "%~dp0..\lib\*" tautic.Main %*
exit /b %ERRORLEVEL%
