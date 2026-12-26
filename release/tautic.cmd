@echo off
setlocal DisableDelayedExpansion
if not defined TAUTIC_STDLIB set "TAUTIC_STDLIB=%~dp0..\stdlib"
set "TAUTIC_JAVA=%~dp0..\runtime\bin\java.exe"
if not exist "%TAUTIC_JAVA%" set "TAUTIC_JAVA=java"
"%TAUTIC_JAVA%" --enable-native-access=ALL-UNNAMED -Dstdout.encoding=UTF-8 -Dstderr.encoding=UTF-8 -cp "%~dp0..\lib\*" tautic.Main %*
exit /b %ERRORLEVEL%
