(define-module (math bessel)
               #:export (j0))
; you can load shared library using full path
;(load-extension "./libguile-bessel.so" "init_bessel")

; Look up the library by name. test.sh puts the local build directory
; on LTDL_LIBRARY_PATH, without architecture-specific system symlinks.

(load-extension "libguile-bessel" "init_bessel")

