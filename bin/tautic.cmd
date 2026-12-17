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
if not exist target mkdir target
set "LAST_LINE="
call sbt -batch -error "compile" "export root / Compile / fullClasspath" > "%CP_CACHE%.tmp"
if errorlevel 1 (
  type "%CP_CACHE%.tmp" 1>&2
  popd
  exit /b 1
)
for /f "usebackq delims=" %%L in ("%CP_CACHE%.tmp") do set "LAST_LINE=%%L"
echo %LAST_LINE%> "%CP_CACHE%"
del "%CP_CACHE%.tmp" >nul 2>&1
popd

:run_cli
rem SET /P truncates long compiler classpaths at 1023 characters.
for /f "usebackq delims=" %%L in ("%CP_CACHE%") do set "CP=%%L"
if "%TAUTIC_STDLIB%"=="" set "TAUTIC_STDLIB=%ROOT_DIR%\stdlib"
java -Dstdout.encoding=UTF-8 -Dstderr.encoding=UTF-8 -cp "%CP%" tautic.Main %*
exit /b %ERRORLEVEL%
