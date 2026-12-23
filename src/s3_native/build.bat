@echo off
set "HERE=%~dp0"
set "OUT=%HERE%..\..\workspace\s3_run\bin"
if not exist "%OUT%" mkdir "%OUT%"
call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul 2>nul
cd /d "%OUT%"
cl /nologo /std:c++20 /O2 /Ob3 /EHsc /utf-8 "%HERE%s3_gen_certs.cpp" /Fe:s3_gen_certs.exe || exit /b 1
cl /nologo /std:c++20 /O2 /Ob3 /EHsc /utf-8 /DCOUNT "%HERE%s3_gen_certs.cpp" /Fe:s3_gen_count.exe /Fo:cnt.obj || exit /b 1
