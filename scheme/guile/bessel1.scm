; you can load shared library using full path
(load-extension "./libguile-bessel.so" "init_bessel")

; Or use the library name when its directory is on LTDL_LIBRARY_PATH,
; as configured by test.sh. No system-wide symlink is needed.

;(load-extension "libguile-bessel" "init_bessel")

(display "(j0 2) = ")(display (j0 2))(newline)
