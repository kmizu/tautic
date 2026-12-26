@echo off
setlocal DisableDelayedExpansion
if not defined TAUTIC_STDLIB set "TAUTIC_STDLIB=%~dp0..\stdlib"
set "TAUTIC_JAVA=%~dp0..\runtime\bin\java.exe"
set "TAUTIC_AOT="
if exist "%TAUTIC_JAVA%" if exist "%~dp0..\lib\tautic.aot" set TAUTIC_AOT="-XX:AOTCache=%~dp0..\lib\tautic.aot" -Xlog:disable
if not exist "%TAUTIC_JAVA%" set "TAUTIC_JAVA=java"
"%TAUTIC_JAVA%" %TAUTIC_AOT% --enable-native-access=ALL-UNNAMED -Dstdout.encoding=UTF-8 -Dstderr.encoding=UTF-8 -cp "@classpath@" tautic.Main %*
exit /b %ERRORLEVEL%
