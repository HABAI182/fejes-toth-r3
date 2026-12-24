@echo off
set "HERE=%~dp0"
set "OUT=%HERE%..\..\workspace\s6_run\bin"
if not exist "%OUT%" mkdir "%OUT%"
call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul 2>nul
cd /d "%OUT%"
cl /nologo /std:c++20 /O2 /Ob3 /EHsc /utf-8 "%HERE%%2.cpp" /Fo:%1.obj /Fe:%1.exe || exit /b 1
cl /nologo /std:c++20 /O2 /Ob3 /EHsc /utf-8 /DCOUNT "%HERE%%2.cpp" /Fe:%1_count.exe /Fo:%1_cnt.obj || exit /b 1
