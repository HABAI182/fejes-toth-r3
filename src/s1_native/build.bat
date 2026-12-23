@echo off
set "HERE=%~dp0"
set "OUT=%HERE%..\..\workspace\s1_run\bin"
if not exist "%OUT%" mkdir "%OUT%"
call "C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul 2>nul
cd /d "%OUT%"
cl /nologo /std:c++20 /O2 /Ob3 /EHsc /fp:strict /arch:AVX2 /utf-8 "%HERE%s1_verify.cpp" /Fe:s1_verify.exe
cl /nologo /std:c++20 /O2 /EHsc /fp:precise /utf-8 "%HERE%s1_dump_author.cpp" /Fe:s1_dump_author.exe
cl /nologo /std:c++20 /O2 /Ob3 /EHsc /fp:strict /arch:AVX2 /utf-8 /DCOUNT "%HERE%s1_verify.cpp" /Fe:s1_verify_count.exe
cl /nologo /std:c++20 /O2 /EHsc /fp:strict /arch:AVX2 /utf-8 "%HERE%s1_primtest.cpp" /Fe:s1_primtest.exe
exit /b %ERRORLEVEL%
