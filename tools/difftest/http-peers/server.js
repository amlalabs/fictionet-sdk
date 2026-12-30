// The common application on Node's http server, on the Unix socket that the
// argument names.
'use strict';
const http = require('node:http');

const groups = (parts) =>
  parts.map((part) => Buffer.from(part, 'latin1').toString('hex') + '.').join('');

const server = http.createServer((request, response) => {
  const content = [];
  request.on('data', (piece) => content.push(piece));
  request.on('end', () => {
    const { method, url, httpVersion, rawHeaders, rawTrailers } = request;
    const absolute = /^https?:\/\/([^/?#]*)/i.exec(url);
    const fields = [];
    let host = '';
    for (let i = 0; i < rawHeaders.length; i += 2) {
      if (rawHeaders[i].toLowerCase() === 'host') {
        host = rawHeaders[i + 1];
      } else {
        fields.push(rawHeaders[i], rawHeaders[i + 1]);
      }
    }
    const authority = absolute ? absolute[1] : host;
    const body = Buffer.concat(content).toString('latin1');
    const seen =
      groups([method, url, httpVersion, authority, body]) +
      groups(fields) + '-' + groups(rawTrailers);
    const reply = /^\/r\/(\d+)\/(\w+)\/(\d+)$/.exec(url) ?? ['', '200', 'length', '3'];
    const status = Number(reply[1]);
    const length = Number(reply[3]);
    const empty = status === 204 || status === 304;
    response.setHeader('seen', seen);
    if (reply[2] === 'length' && !empty) response.setHeader('Content-Length', length);
    if (reply[2] === 'close') response.setHeader('Connection', 'close');
    response.writeHead(status);
    const letters = 'abcdefghijklmnopqrstuvwxyz';
    response.end(empty ? '' : letters.repeat(length / 26 + 1).slice(0, length));
  });
});
// A client that ends its side still gets its answers.
server.httpAllowHalfOpen = true;
server.listen(process.argv[2]);
