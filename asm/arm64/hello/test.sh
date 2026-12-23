#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-hello.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

printf '64 bits system call with AArch64 syntax:  '
as -o "$BUILD/hello_syscall.o" hello_syscall.s
ld -o "$BUILD/hello_syscall" "$BUILD/hello_syscall.o"
"$BUILD/hello_syscall" > "$BUILD/actual"
printf 'Hello World!\n' > "$BUILD/expected"
cmp "$BUILD/expected" "$BUILD/actual"
cat "$BUILD/actual"

printf 'C library write call with AArch64 syntax: '
as -o "$BUILD/hello_write.o" hello_write.s
gcc "$BUILD/hello_write.o" -o "$BUILD/hello_write"
"$BUILD/hello_write" > "$BUILD/actual"
cmp "$BUILD/expected" "$BUILD/actual"
cat "$BUILD/actual"

printf 'printf via macro with AArch64 syntax:    '
as -o "$BUILD/hello_macro.o" hello_macro.s
gcc "$BUILD/hello_macro.o" -o "$BUILD/hello_macro"
"$BUILD/hello_macro" > "$BUILD/actual"
cmp "$BUILD/expected" "$BUILD/actual"
cat "$BUILD/actual"

printf 'printf via AArch64 assembly function:    '
as -o "$BUILD/print_string.o" print_string.s
as -o "$BUILD/hello_function.o" hello_function.s
gcc "$BUILD/hello_function.o" "$BUILD/print_string.o" \
  -o "$BUILD/hello_function_asm"
"$BUILD/hello_function_asm" > "$BUILD/actual"
cmp "$BUILD/expected" "$BUILD/actual"
cat "$BUILD/actual"

printf 'C program via AArch64 assembly function: '
gcc -Wall -Wextra -Werror ../../64bits/hello/hello_function.c \
  "$BUILD/print_string.o" -o "$BUILD/hello_function"
"$BUILD/hello_function" > "$BUILD/actual"
cmp "$BUILD/expected" "$BUILD/actual"
cat "$BUILD/actual"

printf 'C++ program via AArch64 assembly function: '
g++ -Wall -Wextra -Werror ../../64bits/hello/hello_function.cpp \
  "$BUILD/print_string.o" -o "$BUILD/hello_function_cpp"
"$BUILD/hello_function_cpp" > "$BUILD/actual"
cmp "$BUILD/expected" "$BUILD/actual"
cat "$BUILD/actual"

for arguments in 0 1 2 3 4 5 6 7
do
  name=hello_printf_$arguments
  printf 'printf argument example %s with AArch64 syntax: ' "$arguments"
  as -o "$BUILD/$name.o" "$name.s"
  gcc "$BUILD/$name.o" -o "$BUILD/$name"
  "$BUILD/$name" > "$BUILD/actual"
  cmp "$BUILD/expected" "$BUILD/actual"
  cat "$BUILD/actual"
done
