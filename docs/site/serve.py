"""Serves the website locally, telling the browser never to reuse a stale file.

Run from anywhere:

    python3 docs/site/serve.py          # then open http://localhost:8000
    python3 docs/site/serve.py 8080     # on another port

`python3 -m http.server` lets the browser keep its copies of `style.css`, `app.js` and the pages,
so an edit can stay invisible until a hard reload. This server asks the browser to check every
file again on each load.
"""

import functools
import http.server
import pathlib
import sys


class NoCacheHandler(http.server.SimpleHTTPRequestHandler):
    """Serves files with `Cache-Control: no-cache`."""

    def end_headers(self):
        self.send_header("Cache-Control", "no-cache")
        super().end_headers()


def main():
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
    site = pathlib.Path(__file__).resolve().parent
    handler = functools.partial(NoCacheHandler, directory=str(site))
    with http.server.ThreadingHTTPServer(("localhost", port), handler) as server:
        print(f"Serving {site} at http://localhost:{port}")
        server.serve_forever()


if __name__ == "__main__":
    main()
