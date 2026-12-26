; the module foo/bar-module is defined in the file bar-module.scm
; test.sh provides foo/bar-module.scm under a local GUILE_LOAD_PATH
; directory, so no installation under /usr/share/guile is needed

(use-modules (foo bar-module))

(frob 4)  ; frob defined in module foo/bar-module
