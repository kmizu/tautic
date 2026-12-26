@echo off
setlocal
set "SCRIPT_DIR=%~dp0"
for %%I in ("%SCRIPT_DIR%..") do set "ROOT_DIR=%%~fI"
set "CP_CACHE=%ROOT_DIR%\target\.tautic.classpath"
set "CLASSES_DIR=%ROOT_DIR%\target\scala-3.8.4\classes"

set "KERNEL_CLASSES_DIR=%ROOT_DIR%\kernel\target\scala-3.8.4\classes"
if not exist "%CLASSES_DIR%\tautic\Main.class" goto :build_cp
if not exist "%KERNEL_CLASSES_DIR%\tautic\kernel\TypeChecker.class" goto :build_cp
if not exist "%CLASSES_DIR%\tautic\native\io.c" goto :build_cp
if not exist "%CP_CACHE%" goto :build_cp
findstr /l /c:"scala3-compiler" "%CP_CACHE%" >nul || goto :build_cp
findstr /l /c:"%KERNEL_CLASSES_DIR%" "%CP_CACHE%" >nul || goto :build_cp
goto :run_cli

:build_cp
pushd "%ROOT_DIR%"
call sbt -batch -error launcherClasspath 1>&2
if errorlevel 1 (
  popd
  exit /b 1
)
popd

:run_cli
rem SET /P truncates long compiler classpaths at 1023 characters.
for /f "usebackq delims=" %%L in ("%CP_CACHE%") do set "CP=%%L"
if "%TAUTIC_STDLIB%"=="" set "TAUTIC_STDLIB=%ROOT_DIR%\stdlib"
java --enable-native-access=ALL-UNNAMED -Dstdout.encoding=UTF-8 -Dstderr.encoding=UTF-8 -cp "%CP%" tautic.Main %*
exit /b %ERRORLEVEL%
