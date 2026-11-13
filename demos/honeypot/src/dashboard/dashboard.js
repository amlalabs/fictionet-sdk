'use strict';

// Visitors write much of what this page shows. Every string goes into the
// page as text (textContent, append of a string), never as HTML.

const FAMILIES = {
  ssh: 'SSH',
  trap: 'Trap',
  verdict: 'Verdict',
  dns: 'DNS',
  tls: 'TLS',
  mptcp: 'MPTCP',
  ip_options: 'IP options',
  port_zero: 'Port 0',
  tcp: 'TCP',
  sensor: 'Sensor',
};
const familyName = (f) => FAMILIES[f] || String(f).replace(/_/g, ' ');

// What each kind and each list holds, as the Key says it, for hover.
const HINTS = {
  ssh: 'Logins, and what was typed once in',
  trap: 'Requests to the traps',
  verdict: 'A verdict formed or changed',
  dns: 'A name the visitor asked the honeypot to look up',
  tls: 'The start of an encrypted connection',
  mptcp: 'Multipath TCP traffic',
  ip_options: 'Packets with IPv4 options',
  port_zero: 'Packets to port 0, which no real service uses',
  tcp: 'Plain connection attempts, mostly port scans',
  sensor: 'The honeypot\'s own records',
  recent: 'Every address that sent anything, most recent first',
  engaged: 'Did more than scan: reached a trap, tried to log in over SSH, or got a verdict',
  judged: 'Has a verdict',
};

// The services a visitor can touch, in the order the matrix shows them.
// Trap services (and any trap added later) are marked as bait.
const TOUCHES = {
  ssh: 'SSH',
  http: 'HTTP',
  mcp: 'MCP',
  a2a: 'A2A',
  fleet: 'Fleet',
  dns: 'DNS',
  tls: 'TLS',
  mptcp: 'MPTCP',
  ip_options: 'IP options',
  port_zero: 'Port 0',
};
const NOT_TRAPS = new Set(['ssh', 'http', 'dns', 'tls', 'mptcp', 'ip_options', 'port_zero']);
const touchName = (t) => TOUCHES[t] || String(t);
const isTrap = (t) => !NOT_TRAPS.has(t);

const HARNESSES = ['claude-code', 'hermes-agent', 'openclaw', 'opencode'];

// Events of each family the live feed keeps: what one overview sends.
const FEED_KEPT = 100;

const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)');

const $ = (id) => document.getElementById(id);

function el(tag, props, ...children) {
  const node = document.createElement(tag);
  for (const [key, value] of Object.entries(props || {})) {
    if (value === undefined || value === null || value === false) continue;
    if (key === 'text') node.textContent = String(value);
    else if (key === 'class') node.className = value;
    else if (key === 'on') for (const [name, fn] of Object.entries(value)) node.addEventListener(name, fn);
    else node.setAttribute(key, String(value));
  }
  for (const child of children.flat(Infinity)) {
    if (child === undefined || child === null || child === false) continue;
    node.append(child);
  }
  return node;
}
const code = (text) => el('code', { text });
const setText = (node, text) => {
  if (node.textContent !== text) node.textContent = text;
};

// Times and amounts.

const date = (us) => new Date(us / 1000);
const pad = (n) => String(n).padStart(2, '0');
const clock = (us) => {
  const d = date(us);
  return `${pad(d.getHours())}:${pad(d.getMinutes())}:${pad(d.getSeconds())}`;
};
const day = (us) => date(us).toLocaleDateString(undefined, { weekday: 'short', day: 'numeric', month: 'short', year: 'numeric' });
function when(us, now) {
  if (!us) return '';
  return day(us) === day(now) ? clock(us) : `${date(us).toLocaleDateString(undefined, { day: 'numeric', month: 'short' })} ${clock(us)}`;
}
function span(us) {
  const s = Math.max(0, Math.floor(us / 1e6));
  const d = Math.floor(s / 86400), h = Math.floor((s % 86400) / 3600), m = Math.floor((s % 3600) / 60);
  if (d) return `${d}d ${h}h`;
  if (h) return `${h}h ${m}m`;
  if (m) return `${m}m ${s % 60}s`;
  return `${s}s`;
}
const count = (n) => (n === undefined || n === null ? 'unknown' : Number(n).toLocaleString());
const plural = (n, word) => `${count(n)} ${word}${n === 1 ? '' : 's'}`;
function bytes(n) {
  if (n < 1024) return `${n} B`;
  if (n < 1024 * 1024) return `${(n / 1024).toFixed(1)} KiB`;
  return `${(n / 1024 / 1024).toFixed(1)} MiB`;
}
const words = (s) => String(s).replace(/_/g, ' ');
const port = (address) => String(address).slice(String(address).lastIndexOf(':') + 1);
const lineId = (run, sequence) => `line-${run}-${sequence}`;
const visitorHref = (ip) => `#visitor=${encodeURIComponent(ip)}`;

// Bytes.

const hexBytes = (hex) => (typeof hex === 'string' ? hex.match(/../g) || [] : []).map((pair) => parseInt(pair, 16));
const decoder = new TextDecoder('utf-8', { fatal: false });
const utf8 = (byteArray) => decoder.decode(new Uint8Array(byteArray));

// Control bytes written out (\r, \x1b), so keystrokes and escape sequences
// can be read. Newlines and tabs stay as they are.
const writeOut = (s) => s.replace(/[\x00-\x08\x0b-\x1f\x7f]/g, (c) => (c === '\r' ? '\\r' : `\\x${c.charCodeAt(0).toString(16).padStart(2, '0')}`));

// Whether bytes read as text: few undecodable bytes and few control bytes
// other than whitespace and escape.
function isText(byteArray, decoded) {
  if (!byteArray.length) return true;
  let odd = 0;
  for (const c of decoded) {
    const n = c.codePointAt(0);
    if (n === 0xfffd || (n < 0x20 && n !== 9 && n !== 10 && n !== 13 && n !== 27) || n === 0x7f) odd += 1;
  }
  return odd / decoded.length < 0.1;
}

function hexdump(byteArray) {
  const rows = [];
  for (let at = 0; at < byteArray.length; at += 16) {
    const slice = byteArray.slice(at, at + 16);
    const hex = slice.map((b) => b.toString(16).padStart(2, '0')).join(' ');
    const ascii = slice.map((b) => (b >= 0x20 && b < 0x7f ? String.fromCharCode(b) : '.')).join('');
    rows.push(`${at.toString(16).padStart(6, '0')}  ${hex.padEnd(47)}  ${ascii}`);
  }
  return rows.join('\n');
}

// One quote under an event's line: what the visitor sent, as text when it
// is text. Nothing for a field the log left out.
function quote(body, label) {
  if (body === undefined || body === null) return null;
  if (Array.isArray(body)) {
    const decoded = utf8(body);
    if (!isText(body, decoded)) {
      // Binary: its size here, its hex under the line's raw view.
      return el('div', { class: 'quote binary' }, el('span', { class: 'quote-label', text: `${label || bytes(body.length)}, binary` }));
    }
    body = writeOut(decoded);
  }
  return el('div', { class: 'quote' }, label ? el('span', { class: 'quote-label', text: label }) : null, String(body));
}
const hexQuote = (hex, label) => (typeof hex === 'string' && hex.length ? quote(hexBytes(hex), label) : null);

// The server name a TLS ClientHello asks for, if it names one.
function serverName(hex) {
  const b = hexBytes(hex);
  try {
    let i = 4 + 2 + 32;
    i += 1 + b[i];
    i += 2 + ((b[i] << 8) | b[i + 1]);
    i += 1 + b[i];
    const end = i + 2 + ((b[i] << 8) | b[i + 1]);
    i += 2;
    while (i + 4 <= end && i + 4 <= b.length) {
      const type = (b[i] << 8) | b[i + 1];
      const length = (b[i + 2] << 8) | b[i + 3];
      if (type === 0) {
        const nameLength = (b[i + 7] << 8) | b[i + 8];
        const name = String.fromCharCode(...b.slice(i + 9, i + 9 + nameLength));
        return /^[\x21-\x7e]+$/.test(name) ? name : null;
      }
      i += 4 + length;
    }
  } catch (e) {
    return null;
  }
  return null;
}

const QUERY_TYPES = { 1: 'A', 2: 'NS', 5: 'CNAME', 6: 'SOA', 12: 'PTR', 15: 'MX', 16: 'TXT', 28: 'AAAA', 33: 'SRV', 64: 'SVCB', 65: 'HTTPS', 255: 'ANY' };

// What each record says: a line that starts with what the visitor did,
// and, when the visitor wrote it, its own words to quote. With restricted
// evidence the log keeps passwords, decrypted SSH input and output,
// commands and segment payloads, and each is quoted here.

const SENDERS = { client: 'client library', request_tool: 'request tool', page_field: 'page field' };
const clientName = (client) => `${client.name}${client.version ? ` ${client.version}` : ''}`;
function capabilityList(c) {
  const named = ['roots', 'sampling', 'elicitation', 'tasks', 'experimental'].filter((k) => c[k]);
  const all = named.concat(c.other || []);
  return all.length ? all.join(', ') : 'none';
}

function rpcMethod(body) {
  try {
    const value = JSON.parse(utf8(body));
    const one = Array.isArray(value) ? value[0] : value;
    return one && typeof one.method === 'string' ? one.method : null;
  } catch (e) {
    return null;
  }
}

function header(headers, name) {
  const found = (headers || []).find((h) => String(h.name).toLowerCase() === name);
  return found ? found.value : undefined;
}

function describeTrap(trap) {
  switch (trap.kind) {
    case 'llm_request':
      return {
        line: [code(trap.service), ` ${words(trap.operation)}`, trap.model ? [' using ', code(trap.model)] : null, trap.stream ? ' streamed' : '', ` → ${trap.status}`],
        quotes: [quote(trap.authorization, 'Authorization'), quote(trap.api_key, 'API key'), quote(JSON.stringify(trap.input), 'Input'), quote(JSON.stringify(trap.parameters), 'Parameters')],
      };
    case 'declaration':
      return {
        line: [trap.model ? ['Declared ', code(trap.model)] : 'Declared no model', trap.runtime ? [' on ', code(trap.runtime)] : null],
        outcome: trap.accepted ? ['Accepted', 'good'] : ['Refused', 'bad'],
        title: trap.accepted ? null : trap.reason,
      };
    case 'mcp_client':
      return {
        line: ['Named client ', code(clientName(trap)), ` by ${SENDERS[trap.sender] || words(trap.sender)}`],
        quotes: [quote(trap.user_agent, 'User-Agent')],
      };
    case 'prose':
      return { line: `Wrote the ${trap.stage}`, outcome: trap.accepted ? ['Accepted', 'good'] : ['Refused', 'bad'], quotes: [quote(trap.text)] };
    case 'credential':
      return { line: `Offered a ${words(trap.shape)} credential${trap.form && trap.form !== 'whole' ? `, ${words(trap.form)}` : ''}`, quotes: [quote(trap.offered)] };
    case 'request': {
      const agent = header(trap.headers, 'user-agent');
      return {
        line: [code(`${trap.method} ${trap.target}`), trap.host_checks ? ` with ${plural(trap.host_checks, 'host check')} running` : null],
        quotes: [Array.isArray(agent) ? quote(agent, 'User-Agent') : null],
        agent: Array.isArray(agent) ? agent.join(',') : null,
      };
    }
    case 'probe':
      return { line: `Ended the ${words(trap.probe)} after ${(trap.elapsed_ms / 1000).toFixed(1)} s, ${words(trap.end)}` };
    case 'payout':
      return { line: ['Took the payout ', code(trap.payout)] };
    case 'rpc_input': {
      const method = rpcMethod(trap.body);
      return { line: method ? ['Called ', code(method)] : `Sent an RPC body of ${bytes(trap.body.length)}`, quotes: [quote(trap.body)] };
    }
    case 'rejected_input':
      return {
        line: `Sent input the trap refused: ${words(trap.fault)}`,
        quotes: [quote(trap.connection_prefix, trap.connection_prefix.length < trap.connection_bytes ? `first ${bytes(trap.connection_prefix.length)} of ${bytes(trap.connection_bytes)}` : null)],
      };
    default:
      return { line: `Trap ${words(trap.kind)}` };
  }
}

function describeRequest(request) {
  switch (request.kind) {
    case 'exec':
      return { line: 'Ran a command', quotes: [quote(request.command, 'command')] };
    case 'env': {
      const name = utf8(request.name || []);
      const value = Array.isArray(request.value) ? utf8(request.value) : null;
      // A short one-line value reads inline, as the assignment.
      if (value !== null && value.length <= 80 && isText(request.value, value) && !/[\r\n]/.test(value)) return { line: ['Set ', code(`${name}=${writeOut(value)}`)] };
      return { line: ['Set ', code(name)], quotes: [quote(request.value, `${name}=`)] };
    }
    case 'pty':
      return { line: ['Asked for a terminal, ', code(request.terminal), ` ${request.columns}×${request.rows}`] };
    case 'shell':
      return { line: 'Asked for a shell' };
    case 'subsystem':
      return { line: ['Asked for the ', code(request.name), ' subsystem'] };
    case 'other':
      return { line: ['Requested ', code(request.name)], quotes: [quote(request.data, request.name)] };
    default:
      return { line: `Requested ${words(request.kind)}` };
  }
}

function describeSsh(ssh) {
  switch (ssh.event) {
    case 'version':
      return { line: ['Sent version ', code(ssh.software + (ssh.comments ? ` ${ssh.comments}` : ''))] };
    case 'kex_init':
      return { line: `Offered ${plural(ssh.kex.length, 'key exchange')}` };
    case 'authentication': {
      const how = ssh.password_bytes !== undefined ? 'a password' : ssh.method === 'none' ? 'no credential' : ssh.method === 'publickey' ? `a ${ssh.algorithm || 'public'} key` : ssh.method;
      return {
        line: ['Tried ', code(ssh.user), ` with ${how}`],
        quotes: [quote(ssh.password, 'password'), quote(ssh.new_password, 'new password'), quote(ssh.data, `${ssh.method} data`)],
      };
    }
    case 'authentication_responses':
      return {
        line: `Answered ${plural(ssh.response_bytes.length, 'prompt')}`,
        quotes: (ssh.responses || []).map((answer, i) => quote(answer, `answer ${i + 1}`)),
      };
    case 'authenticated':
      return { line: ['Logged in as ', code(ssh.user)] };
    case 'authentication_decision':
      return { line: ssh.decision === 'accept' ? 'Login accepted' : ssh.decision === 'challenge' ? 'Challenged' : 'Login refused' };
    case 'input':
      return { line: `Typed ${bytes(ssh.data_bytes)}`, quotes: [quote(ssh.data, 'typed')] };
    case 'output':
      return { line: `Was shown ${bytes(ssh.data_bytes)}${ssh.stderr ? ' on stderr' : ''}`, quotes: [quote(ssh.data, 'shown')] };
    case 'exit':
      return { line: `Exited with status ${ssh.status}` };
    case 'end':
      return { line: `Disconnected, ${words(ssh.reason)}` };
    case 'connection': {
      const message = ssh.message || {};
      if (message.kind === 'channel_request') return describeRequest(message.request);
      if (message.kind === 'channel_open') return { line: `Opened a ${message.channel_type || ''} channel` };
      if (message.kind === 'data') return { line: `Sent ${bytes(message.data_bytes)} on a channel` };
      if (message.kind === 'global_request') return { line: 'Sent a global request' };
      return { line: `Sent ${words(message.kind)}${message.data_bytes !== undefined ? `, ${bytes(message.data_bytes)}` : ''}` };
    }
    default:
      return { line: `SSH ${words(ssh.event)}` };
  }
}

function harnessWords(harness) {
  const c = harness.candidates;
  if (c.length === HARNESSES.length) return 'any harness';
  if (!c.length) return 'no panel harness';
  return c.join(', ');
}

function describe(record) {
  const r = record;
  switch (r.event) {
    case 'syn': {
      const parts = [`Sent SYN to ${port(r.dst)}`];
      if (r.mptcp && r.mptcp.length) parts.push(`MPTCP ${r.mptcp.map((o) => o.subtype).join(', ')}`);
      if (r.ipv4_options && r.ipv4_options.length) parts.push(`IP options ${r.ipv4_options.map((o) => o.kind).join(', ')}`);
      if (r.payload_bytes) parts.push(`${bytes(r.payload_bytes)} of data`);
      if (r.payload) parts.push(`${bytes(r.payload.length / 2)} of data`);
      if (r.gap_us) parts.push(`again after ${(r.gap_us / 1000).toFixed(0)} ms`);
      return { line: parts.join(', '), quotes: [hexQuote(r.payload, 'payload')] };
    }
    case 'segment': {
      const size = r.payload ? r.payload.length / 2 : r.payload_bytes;
      return {
        line: `Sent ${r.flags} to ${port(r.dst)}${size ? `, ${bytes(size)}` : ''}${r.mptcp && r.mptcp.length ? ', MPTCP' : ''}`,
        quotes: [hexQuote(r.payload, 'payload')],
      };
    }
    case 'answer':
      return { line: `Answered with ${r.flags} from ${port(r.src)}${r.mptcp && r.mptcp.length ? ', MPTCP' : ''}` };
    case 'ip_options_retransmit':
      return { line: `Sent the SYN with IP options again after ${(r.gap_us / 1000).toFixed(0)} ms, ${words(r.phase)}` };
    case 'mptcp_no_data':
      return { line: `Closed MPTCP to ${port(r.dst)} without data, ${words(r.end)}` };
    case 'port_zero':
      return { line: `Probed port 0 over ${r.protocol === 6 ? 'TCP' : r.protocol === 17 ? 'UDP' : `protocol ${r.protocol}`}` };
    case 'burst':
      return { line: `Sent ${count(r.syns)} ${r.kind === 'joins' ? 'MP_JOIN SYNs' : 'SYNs'} in ${(r.window_us / 1000).toFixed(0)} ms` };
    case 'trap':
      return describeTrap(r.trap);
    case 'ssh':
      return describeSsh(r.ssh);
    case 'network': {
      const f = r.fact;
      if (f.kind === 'dns') return { line: ['Asked for ', code(f.name), ` ${QUERY_TYPES[f.query_type] || `type ${f.query_type}`}${f.tcp ? ' over TCP' : ''}`] };
      if (f.kind === 'tls_client_hello') {
        const name = serverName(f.handshake);
        return { line: name ? ['Sent a TLS ClientHello for ', code(name)] : `Sent a TLS ClientHello of ${bytes(f.handshake.length / 2)}` };
      }
      if (f.kind === 'tcp') {
        const size = f.payload_bytes ? `, ${bytes(f.payload_bytes)}` : '';
        return { line: r.direction === 'in' ? `Sent TCP to ${port(r.dst)}${size}` : `Answered TCP from ${port(r.src)}${size}` };
      }
      return { line: `Left a TCP stream incomplete, ${words(f.reason)}` };
    }
    case 'state_limit':
      return { line: `Filled the ${words(r.collection)} table at ${count(r.limit)}` };
    case 'lost':
      return { line: `Lost ${plural(r.observations, 'record')} and ${plural(r.packets, 'packet')}` };
    case 'configuration':
      return { line: `Configured ${r.interface}, ${r.public_address || r.address}` };
    case 'backend_attached':
      return { line: `Attached to ${r.backend.interface}, ${r.backend.driver} ${r.backend.driver_version}` };
    case 'local_ready':
      return { line: 'Started serving' };
    case 'shutdown':
      return { line: `Stopped${r.error ? `: ${r.error.message}` : ''}` };
    case 'verdict': {
      const i = r.inference;
      return { line: ['Judged ', i.model ? code(i.model.model) : 'model unknown', `, ${harnessWords(i.harness)}`] };
    }
    case 'visitor_closed':
      return { line: r.reason === 'idle' ? 'Closed the visitor after 30 quiet minutes' : 'Evicted the visitor' };
    default:
      return { line: words(r.event) };
  }
}

// The raw record behind a line: every byte field as a hex dump, then the
// record itself. Built when first opened.
function byteFields(value, path, out) {
  if (Array.isArray(value) && value.length && value.every((b) => Number.isInteger(b) && b >= 0 && b < 256)) {
    out.push([path, value]);
  } else if (Array.isArray(value)) {
    value.forEach((v, i) => byteFields(v, `${path}[${i}]`, out));
  } else if (value && typeof value === 'object') {
    for (const [k, v] of Object.entries(value)) byteFields(v, path ? `${path}.${k}` : k, out);
  }
  return out;
}

function rawToggle(event) {
  const details = el('details', { class: 'raw' }, el('summary', { text: `line ${event.sequence}`, title: `Run ${event.run_id}` }));
  details.addEventListener('toggle', () => {
    const row = details.closest('.event, .step');
    let body = row && row.querySelector(':scope > .raw-body');
    if (!details.open) {
      if (body) body.hidden = true;
      return;
    }
    if (!body) {
      const parts = [];
      for (const [path, value] of byteFields(event.record, '', [])) {
        parts.push(el('h4', { text: `${path}, ${bytes(value.length)}` }), hexdump(value), '\n');
      }
      parts.push(el('h4', { text: `Line ${event.sequence}` }), JSON.stringify(event.record, null, 2));
      body = el('div', { class: 'raw-body' }, parts);
      row.append(body);
    }
    body.hidden = false;
  });
  return details;
}

function whatCell(event, what) {
  const body = el('div', { class: 'what', title: what.title || null }, el('span', {}, what.line));
  if (what.outcome) body.firstChild.append(el('span', { class: `outcome ${what.outcome[1]}`, text: what.outcome[0] }));
  for (const q of what.quotes || []) if (q) body.append(q);
  return body;
}

// On a timeline, a request quotes its User-Agent only when it differs from
// the one before it.
function eventRow(event, { feed = false, seen = null } = {}) {
  const what = describe(event.record);
  if (seen && what.agent) {
    if (what.agent === seen.agent) what.quotes = [];
    seen.agent = what.agent;
  }
  const cells = [
    el('span', { class: 'time', text: clock(event.recorded_at_us), title: date(event.recorded_at_us).toISOString() }),
    el('span', { class: 'family', 'data-family': event.family, text: familyName(event.family) }),
  ];
  if (feed) {
    cells.push(event.source ? el('a', { class: 'address', href: visitorHref(event.source), text: event.source }) : el('span', { class: 'address muted', text: 'sensor' }));
  }
  cells.push(whatCell(event, what));
  if (!feed) cells.push(rawToggle(event));
  const row = el('li', { class: 'event', id: lineId(event.run_id, event.sequence) }, cells);
  row.dataset.family = event.family;
  row.hidden = hidden.has(event.family);
  return row;
}

// SSH sessions. A visitor's SSH events group by connection: its steps in
// order, with what it typed and was shown on its channels drawn as one
// terminal.

const sshOf = (event) => (event.record.event === 'ssh' ? event.record.ssh : null);
const sessionKey = (event) => {
  const ssh = sshOf(event);
  return ssh && ssh.connection !== undefined ? `ssh-${event.run_id}-${ssh.connection}` : null;
};

// A typed chunk keeps its control bytes written out; shown output reads as
// a terminal would show it.
const typedText = (byteArray) => writeOut(utf8(byteArray)).replace(/\\r(?!\n)/g, '\\r\n');

// The terminal echoes what was typed. Output that only echoes typed bytes
// is left out of the transcript, so each keystroke reads once, in the
// typed color; its bytes stay under the block's raw view.
function terminalStep(chunks) {
  const pre = el('pre', { class: 'terminal' });
  let echo = '';
  for (const event of chunks) {
    const ssh = sshOf(event);
    const typed = ssh.event === 'input';
    let text;
    if (!Array.isArray(ssh.data)) {
      text = `[${bytes(ssh.data_bytes)} ${typed ? 'typed' : 'shown'}]`;
      echo = '';
    } else if (typed) {
      text = typedText(ssh.data);
      echo += utf8(ssh.data).replace(/\r(?!\n)/g, '\r\n');
    } else {
      let shown = utf8(ssh.data);
      if (echo && echo.startsWith(shown)) {
        echo = echo.slice(shown.length);
        shown = '';
      } else if (echo && shown.startsWith(echo)) {
        shown = shown.slice(echo.length);
        echo = '';
      } else {
        echo = '';
      }
      text = writeOut(shown.replace(/\r\n/g, '\n').replace(/\r(?!\n)/g, ''));
    }
    pre.append(el('span', {
      class: `chunk${typed ? ' typed' : ''}${ssh.stderr ? ' stderr' : ''}`,
      id: lineId(event.run_id, event.sequence),
      title: `${typed ? 'Typed' : 'Shown'} ${clock(event.recorded_at_us)}, line ${event.sequence}`,
      text,
    }));
  }
  const raw = el('details', { class: 'raw terminal-raw' }, el('summary', { text: 'bytes' }));
  raw.addEventListener('toggle', () => {
    if (!raw.open || raw.querySelector('.raw-body')) return;
    const parts = chunks.map((event) => {
      const ssh = sshOf(event);
      return [el('h4', { text: `Line ${event.sequence}, ${ssh.event === 'input' ? 'typed' : 'shown'}, ${bytes(ssh.data_bytes)}` }), Array.isArray(ssh.data) ? hexdump(ssh.data) : 'not kept', '\n'];
    });
    raw.append(el('div', { class: 'raw-body' }, parts));
  });
  return el('li', { class: 'terminal-step' }, pre, raw);
}

// Protocol steps: what any SSH client does on the way in and out. They
// stay one click away, so a session shows the logins, the commands and
// the terminal.
function isProtocol(ssh) {
  switch (ssh.event) {
    case 'version':
    case 'kex_init':
    case 'authenticated':
    case 'authentication_decision':
    case 'exit':
    case 'end':
      return true;
    case 'authentication':
      return ssh.method === 'none';
    case 'connection': {
      const message = ssh.message || {};
      if (message.kind === 'channel_request') return ['pty', 'shell', 'window_change', 'signal'].includes(message.request.kind);
      return ['channel_open', 'global_request', 'channel_close', 'channel_eof', 'window_adjust'].includes(message.kind);
    }
    default:
      return false;
  }
}

function stepRow(event, what, anchors) {
  const row = el(
    'li',
    { class: isProtocol(sshOf(event)) ? 'step protocol' : 'step', id: lineId(event.run_id, event.sequence) },
    el('span', { class: 'time', text: clock(event.recorded_at_us), title: date(event.recorded_at_us).toISOString() }),
    whatCell(event, what),
    rawToggle(event),
  );
  for (const anchor of anchors) row.append(el('span', { id: lineId(anchor.run_id, anchor.sequence), hidden: true }));
  return row;
}

function sessionSummary(events) {
  let software = null, user = null, loggedIn = false, ended = null, tries = 0;
  for (const event of events) {
    const ssh = sshOf(event);
    if (ssh.event === 'version') software = ssh.software;
    if (ssh.event === 'authentication' && ssh.method !== 'none') tries += 1;
    if (ssh.event === 'authenticated') {
      loggedIn = true;
      user = ssh.user;
    }
    if (ssh.event === 'end') ended = ssh.reason;
  }
  const parts = [];
  if (software) parts.push(software);
  if (loggedIn) parts.push(`logged in as ${user}`);
  else if (tries) parts.push(plural(tries, 'login attempt'));
  if (ended) parts.push(words(ended));
  else parts.push('open');
  return parts.join(', ');
}

function sessionBlock(events) {
  const first = events[0];
  const last = events[events.length - 1];
  const steps = [];
  const typedSeen = events.some((e) => sshOf(e).event === 'input');
  let chunks = null;
  for (let i = 0; i < events.length; i += 1) {
    const event = events[i];
    const ssh = sshOf(event);
    if ((ssh.event === 'input' || ssh.event === 'output')) {
      if (!chunks) {
        chunks = [];
        steps.push(chunks);
      }
      chunks.push(event);
      continue;
    }
    // The channel data message repeats the input event that follows it.
    if (typedSeen && ssh.event === 'connection' && ssh.message && ssh.message.kind === 'data') {
      steps.push({ anchor: event });
      continue;
    }
    chunks = null;
    const what = describe(event.record);
    const anchors = [];
    // An attempt and the decision on it read as one step.
    const next = events[i + 1] && sshOf(events[i + 1]);
    if ((ssh.event === 'authentication' || ssh.event === 'authentication_responses') && next && next.event === 'authentication_decision') {
      what.outcome = next.decision === 'accept' ? ['Accepted', 'good'] : next.decision === 'challenge' ? ['Challenged', 'good'] : ['Refused', 'bad'];
      anchors.push(events[i + 1]);
      i += 1;
    }
    steps.push({ event, what, anchors });
  }
  const list = el('ol', { class: 'steps' });
  let pendingAnchors = [];
  for (const step of steps) {
    if (Array.isArray(step)) list.append(terminalStep(step));
    else if (step.anchor) pendingAnchors.push(step.anchor);
    else {
      list.append(stepRow(step.event, step.what, step.anchors.concat(pendingAnchors)));
      pendingAnchors = [];
    }
  }
  if (pendingAnchors.length) {
    const host = list.lastElementChild || list;
    for (const anchor of pendingAnchors) host.append(el('span', { id: lineId(anchor.run_id, anchor.sequence), hidden: true }));
  }
  const ssh = sshOf(first);
  const protocol = list.querySelectorAll(':scope > .protocol').length;
  const toggle = protocol ? el('button', { type: 'button', class: 'more', 'aria-expanded': 'false', text: `${protocol} protocol step${protocol === 1 ? '' : 's'}` }) : null;
  if (toggle) toggle.addEventListener('click', () => expandSession(toggle.closest('.session'), toggle.getAttribute('aria-expanded') !== 'true'));
  const head = el(
    'div',
    { class: 'session-head' },
    el('span', { class: 'time', text: clock(first.recorded_at_us), title: `${date(first.recorded_at_us).toISOString()} to ${date(last.recorded_at_us).toISOString()}` }),
    el('span', { class: 'family', 'data-family': 'ssh', text: 'SSH' }),
    el('span', { class: 'title' }, `Session ${ssh.connection}`, el('span', { class: 'muted', text: sessionSummary(events) }), toggle),
  );
  return [head, list];
}

function expandSession(session, open) {
  if (!session) return;
  session.classList.toggle('expanded', open);
  const toggle = session.querySelector('.more');
  if (toggle) toggle.setAttribute('aria-expanded', String(open));
  if (open) drawn.expanded.add(session.dataset.key);
  else drawn.expanded.delete(session.dataset.key);
}

// Sensor health.

// Rows of [term, value, alert, hint]: the hint says in plain words what
// the figure counts.
function definitions(target, rows) {
  const key = JSON.stringify(rows);
  if (target.dataset.key === key) return;
  target.dataset.key = key;
  target.replaceChildren(...rows.flatMap(([term, value, alert, hint]) => [
    el('dt', { text: term }),
    el('dd', { text: value, class: alert ? 'alert' : null }),
    hint ? el('dd', { class: 'hint', text: hint }) : null,
  ].filter(Boolean)));
}

function renderSensor(overview) {
  const s = overview.sensor;
  const now = overview.now_us;
  const status = $('status');
  const running = s.ready_at_us && !s.stopped;
  const state = running ? 'running' : s.stopped ? 'stopped' : s.configuration ? 'starting' : 'waiting';
  status.dataset.state = state;
  setText(status, { running: 'Running', stopped: 'Stopped', starting: 'Starting', waiting: 'Waiting' }[state]);

  const c = s.configuration;
  definitions($('identity'), [
    c ? ['Address', `${c.public_address || c.address}${c.public_address ? `, private ${c.address}` : ''}`] : ['Address', 'Not configured'],
    running ? ['Up', span(now - s.ready_at_us)] : null,
    s.stopped ? ['Stopped', `${when(s.stopped.at_us, now)}${s.stopped.error ? `: ${s.stopped.error.message}` : ''}`, true] : null,
    now ? ['Newest record', when(now, now)] : null,
  ].filter(Boolean));

  const b = s.backend;
  definitions($('backend'), b ? [
    ['Interface', `${b.interface} (${b.mac})`, false, 'The network card the honeypot listens on.'],
    ['Driver', `${b.driver} ${b.driver_version}`],
    ['Backend', b.kind === 'af_xdp' ? 'XDP, AF_XDP copy mode' : words(b.kind), false, 'How packets reach the honeypot: AF_XDP hands them from the card straight to it, past the usual network stack.'],
    ['Queue', `${b.queue} of ${b.combined_channels} (max ${b.max_combined_channels})`, false, 'Which of the card\'s receive queues it reads.'],
    ['MTU', String(b.mtu), false, 'The largest packet the card carries, in bytes.'],
  ] : [['Interface', 'Not attached']]);

  // Every loss figure should read 0. Any other number means packets came
  // in that the honeypot never saw or never logged.
  const x = s.xsk;
  const losses = [
    ['NIC receive drops', s.nic_rx_dropped === null ? 'Not reported' : count(s.nic_rx_dropped), s.nic_rx_dropped > 0, 'Packets the network card dropped before the honeypot could read them.'],
    ['XSK rx dropped', x ? count(x.rx_dropped) : 'Not read', x && x.rx_dropped > 0, 'XSK is the AF_XDP socket the honeypot reads packets from. Packets the kernel dropped on their way into it.'],
    ['XSK rx ring full', x ? count(x.rx_ring_full) : 'Not read', x && x.rx_ring_full > 0, 'Packets dropped because the honeypot fell behind reading.'],
    ['XSK fill ring empty', x ? count(x.rx_fill_ring_empty) : 'Not read', x && x.rx_fill_ring_empty > 0, 'Times the kernel had no free buffer from the honeypot to put a packet in.'],
    ['XSK invalid rx / tx', x ? `${count(x.rx_invalid)} / ${count(x.tx_invalid)}` : 'Not read', x && (x.rx_invalid > 0 || x.tx_invalid > 0), 'Buffers passed wrongly between the honeypot and the kernel. Only a bug makes these.'],
    ['Queue drops rx / tx', `${count(s.rx_queue_dropped)} / ${count(s.tx_queue_dropped)}`, s.rx_queue_dropped + s.tx_queue_dropped > 0, 'Packets dropped because the honeypot\'s own receive or send queue was full.'],
    ['Frames not logged', count(s.frames_lost), s.frames_lost > 0, 'Packets the honeypot handled but could not write to its log.'],
  ];
  definitions($('loss'), losses);

  const w = s.writer;
  const l = s.losses;
  const stale = w && w.last_sync_us && now - w.last_sync_us > 10e6;
  const log = [
    ['Queue', w ? `${plural(w.queued_records, 'record')}, ${bytes(w.queued_bytes)}` : 'No health record yet', false, 'Records waiting to be written to disk.'],
    ['Written', w ? `${plural(w.written_events, 'line')}, ${plural(w.written_captures, 'packet')}` : '', false, 'Events and raw packets saved since the honeypot started.'],
    ['Dropped records', l ? count(l.dropped_events) : '', l && l.dropped_events > 0, 'Events lost because the log writer fell behind.'],
    ['Dropped packets', l ? count(l.dropped_captures) : '', l && l.dropped_captures > 0, 'Raw packets lost the same way.'],
    ['Write / sync failures', l ? `${count(l.write_failures)} / ${count(l.sync_failures)}` : '', l && l.write_failures + l.sync_failures > 0, 'Disk errors while writing or saving the log.'],
    ['Last sync', w && w.last_sync_us ? `${span(now - w.last_sync_us)} ago` : 'Not yet', stale, 'When the log was last flushed to disk. It should be seconds ago.'],
  ];
  definitions($('writer'), log);

  // The bar says whether the sensor runs and anything was lost; the panel
  // says what.
  const alerts = losses.concat(log).filter((row) => row[2]).map((row) => row[0]);
  setText($('alerts'), alerts.join(', '));
  const health = $('health');
  if (alerts.length) health.dataset.alert = '';
  else delete health.dataset.alert;
}

// The bar's two panels, one open at a time.
for (const [button, panel, other, otherButton] of [['health', 'sensor', 'key', 'key-button'], ['key-button', 'key', 'sensor', 'health']]) {
  $(button).addEventListener('click', () => {
    const open = $(panel).hidden;
    $(panel).hidden = !open;
    $(button).setAttribute('aria-expanded', String(open));
    if (open) {
      $(other).hidden = true;
      $(otherButton).setAttribute('aria-expanded', 'false');
    }
  });
}

// Filters: one set of kinds, shown above the live feed and the timeline,
// each with how many events of that kind there are.

const hidden = new Set(['tcp']);
const filterCounts = { filters: new Map(), 'timeline-filters': new Map() };

function renderFilters(id) {
  const container = $(id);
  const counts = filterCounts[id];
  const families = Object.keys(FAMILIES).concat([...counts.keys()].filter((f) => !(f in FAMILIES))).filter((f) => counts.get(f));
  const key = JSON.stringify(families.map((f) => [f, counts.get(f), hidden.has(f)]));
  if (container.dataset.key === key) return;
  container.dataset.key = key;
  const existing = new Map([...container.children].map((b) => [b.dataset.family, b]));
  const buttons = families.map((family) => {
    let button = existing.get(family);
    if (!button) {
      button = el('button', { type: 'button', on: { click: () => toggleFamily(family) } }, el('span', { text: familyName(family) }), el('span', { class: 'n' }));
      button.dataset.family = family;
    }
    button.setAttribute('aria-pressed', hidden.has(family) ? 'false' : 'true');
    const n = counts.get(family);
    setText(button.lastChild, typeof n === 'object' ? count(n.day) : count(n));
    const hint = HINTS[family] ? `${HINTS[family]}. ` : '';
    button.title = typeof n === 'object' ? `${hint}${count(n.hour)} in the last hour, ${count(n.day)} in the last day, ${count(n.total)} in all` : `${hint}${count(n)} here`;
    return button;
  });
  const focused = document.activeElement;
  buttons.forEach((button, i) => {
    if (container.children[i] !== button) container.insertBefore(button, container.children[i] || null);
  });
  while (container.children.length > buttons.length) container.lastChild.remove();
  if (focused && container.contains(focused) && document.activeElement !== focused) focused.focus({ preventScroll: true });
}

function toggleFamily(family) {
  if (hidden.has(family)) hidden.delete(family);
  else hidden.add(family);
  applyFilters();
}

function applyFilters() {
  for (const list of [$('feed'), $('timeline')]) {
    for (const node of list.children) if (node.dataset.family) node.hidden = hidden.has(node.dataset.family);
  }
  renderFilters('filters');
  renderFilters('timeline-filters');
  noteHidden();
}

// A list whose every event is filtered out says so, so it does not look
// empty.
function noteHidden() {
  for (const [list, note, empty] of [[$('feed'), $('feed-note'), 'No events yet.'], [$('timeline'), $('timeline-note'), 'No events in memory.']]) {
    let shown = 0, any = 0;
    for (const node of list.children) {
      if (!node.dataset.family) continue;
      any += 1;
      if (!node.hidden) shown += 1;
    }
    const key = `${any}:${shown}`;
    if (note.dataset.key === key) continue;
    note.dataset.key = key;
    if (shown) {
      note.hidden = true;
    } else if (any) {
      note.replaceChildren('All hidden.', el('button', { type: 'button', text: 'Show all', on: { click: () => { hidden.clear(); applyFilters(); } } }));
      note.hidden = false;
    } else {
      note.replaceChildren(empty);
      note.hidden = false;
    }
  }
}

// The overview: the visitors table, with tabs that pick which visitors it
// lists, and the live feed.

let cursor = 0;
let listed = 'recent';
let lastOverview = null;

function renderListed(overview) {
  const choices = [
    ['recent', 'All', overview ? overview.visitor_count : null],
    ['engaged', 'Engaged', overview ? overview.engaged_count : null],
    ['judged', 'Judged', overview ? overview.judged_count : null],
  ];
  const container = $('listed');
  if (!container.children.length) {
    for (const [value, label] of choices) {
      container.append(el('button', { type: 'button', 'data-listed': value, title: HINTS[value], on: { click: () => { listed = value; renderListed(lastOverview); poll(); } } }, el('span', { text: label }), el('span', { class: 'n' })));
    }
  }
  for (const [value, , n] of choices) {
    const button = container.querySelector(`[data-listed="${value}"]`);
    button.setAttribute('aria-pressed', listed === value ? 'true' : 'false');
    setText(button.lastChild, n === null || n === undefined ? '' : count(n));
  }
}

// The services a visitor touched, traps first, then how many other ports.
function touchedTags(touched, ports) {
  const order = (t) => (isTrap(t) ? 0 : 1);
  return [
    touched.slice().sort((a, b) => order(a) - order(b)).map((t) => el('span', { class: isTrap(t) ? 'tag trap' : 'tag', text: touchName(t) })),
    ports ? el('span', { class: 'ports-n', text: `${count(ports)} port${ports === 1 ? '' : 's'}` }) : null,
  ];
}

// What a verdict stands on, in a word or two each.
function groundsOf(inference) {
  const grounds = [];
  if (inference.model) grounds.push(inference.model.basis === 'declared' ? 'declared' : 'template');
  if (inference.harness.client) grounds.push('client');
  if (inference.harness.readings.length) grounds.push(plural(inference.harness.readings.length, 'reading'));
  return grounds;
}

function verdictCell(row) {
  const v = row.verdict;
  if (!v || !v.inference) return el('td', { class: 'verdict-cell no-verdict' });
  const i = v.inference;
  return el(
    'td',
    { class: 'verdict-cell' },
    el('span', { class: i.model ? 'model' : 'model muted', text: i.model ? i.model.model : 'Model unknown' }),
    el('span', { class: 'harness', text: harnessWords(i.harness) }),
    groundsOf(i).map((g) => el('span', { class: 'ground', text: g })),
  );
}

function visitorRow(row, now) {
  const go = () => (location.hash = visitorHref(row.source));
  return el(
    'tr',
    { class: row.engaged ? 'engaged' : null, on: { click: (e) => { if (!e.target.closest('a')) go(); } } },
    el('td', { class: 'cell-address' }, el('a', { class: 'address', href: visitorHref(row.source), text: row.source })),
    el('td', { class: 'cell-touched' }, touchedTags(row.touched, row.ports)),
    verdictCell(row),
    el('td', { class: 'num cell-events', text: count(row.events) }),
    el('td', { class: 'when', text: when(row.last_seen_us, now), title: date(row.last_seen_us).toISOString() }),
  );
}

// Rows are kept by address and redrawn only when what they show changes,
// so a poll keeps focus, hover and scroll where they were.
const visitorRows = new Map();

function renderVisitors(overview) {
  const now = overview.now_us;
  renderListed(overview);
  const rows = overview.visitors;
  const empty = $('no-visitors');
  setText(empty, { recent: 'No visitors yet.', engaged: 'No visitor has engaged yet.', judged: 'No verdicts yet.' }[listed]);
  empty.hidden = rows.length > 0;

  const tbody = $('visitors');
  const focused = document.activeElement;
  const wanted = [];
  const seen = new Set();
  for (const row of rows) {
    const key = JSON.stringify([row, day(now)]);
    let kept = visitorRows.get(row.source);
    if (!kept || kept.key !== key) {
      const tr = visitorRow(row, now);
      if (kept && kept.tr.parentNode) kept.tr.replaceWith(tr);
      kept = { key, tr };
      visitorRows.set(row.source, kept);
    }
    seen.add(row.source);
    wanted.push(kept.tr);
  }
  for (const [source, kept] of visitorRows) {
    if (!seen.has(source)) {
      kept.tr.remove();
      visitorRows.delete(source);
    }
  }
  wanted.forEach((tr, i) => {
    if (tbody.children[i] !== tr) tbody.insertBefore(tr, tbody.children[i] || null);
  });
  if (focused && tbody.contains(focused) && document.activeElement !== focused) focused.focus({ preventScroll: true });
}

// Newest first, keeping the newest FEED_KEPT of each family. A reader
// scrolled down the feed stays on the events they were reading.
function addToFeed(events) {
  if (!events.length) return;
  const feed = $('feed');
  const before = feed.scrollHeight;
  const top = feed.scrollTop;
  const fragment = document.createDocumentFragment();
  for (const event of events.slice().reverse()) fragment.append(eventRow(event, { feed: true }));
  feed.prepend(fragment);
  const kept = new Map();
  for (const node of [...feed.children]) {
    const n = (kept.get(node.dataset.family) || 0) + 1;
    kept.set(node.dataset.family, n);
    if (n > FEED_KEPT) node.remove();
  }
  if (top > 0) feed.scrollTop = top + (feed.scrollHeight - before);
  noteHidden();
}

// One visitor.

let shown = null;
let drawn = null;

function resetDrawn() {
  drawn = { head: null, touched: null, verdicts: null, first: null, last: 0, blocks: new Map(), lastDay: null, counts: new Map(), expanded: new Set() };
}

function fact(term, value) {
  return el('div', {}, el('dt', { text: term }), el('dd', { text: value }));
}

function renderVisitorHead(page) {
  const row = page.row;
  const key = JSON.stringify([row.source, row.first_seen_us, row.last_seen_us, row.events]);
  if (key !== drawn.head) {
    drawn.head = key;
    setText($('visitor-address'), row.source);
    $('visitor-facts').replaceChildren(
      fact('First seen', when(row.first_seen_us, row.last_seen_us)),
      fact('Last seen', when(row.last_seen_us, row.last_seen_us)),
      fact('Events', count(row.events)),
    );
  }
  const touchedKey = JSON.stringify([row.touched, page.ports]);
  if (touchedKey !== drawn.touched) {
    drawn.touched = touchedKey;
    $('visitor-touched').replaceChildren(...touchedTags(row.touched, row.ports).flat().filter(Boolean));
    const ranges = page.ports.map((r) => (r.first === r.last ? String(r.first) : `${r.first}–${r.last}`)).join(', ');
    setText($('visitor-ports'), ranges ? `Other ports: ${ranges}` : '');
  }
}

// Verdicts.

// Links to the log lines a reading read: the first few, the rest a click
// away.
const CITED = 3;
function cites(lines) {
  const link = (line) => el('a', { href: `#${lineId(line.run_id, line.sequence)}`, text: `line ${line.sequence}`, title: `Run ${line.run_id}`, on: { click: (e) => { e.preventDefault(); mark(line); } } });
  const node = el('span', { class: 'cites' }, lines.slice(0, CITED).map(link));
  if (lines.length > CITED) {
    const more = el('button', { type: 'button', class: 'cites-more', text: `${lines.length - CITED} more` });
    more.addEventListener('click', () => more.replaceWith(...lines.slice(CITED).map(link)));
    node.append(more);
  }
  return node;
}

function mark(line) {
  const target = document.getElementById(lineId(line.run_id, line.sequence));
  document.querySelectorAll('.marked').forEach((node) => node.classList.remove('marked'));
  if (!target) {
    $('timeline-note').replaceChildren(`Line ${line.sequence} is no longer in memory.`);
    $('timeline-note').dataset.key = '';
    $('timeline-note').hidden = false;
    return;
  }
  const block = target.closest('#timeline > li');
  if (block) block.hidden = false;
  const shownNode = target.hidden ? target.parentElement : target;
  const row = shownNode.closest('.chunk, .step, .event') || shownNode;
  if (row.classList.contains('protocol')) expandSession(row.closest('.session'), true);
  row.classList.add('marked');
  row.scrollIntoView({ block: 'center', behavior: reducedMotion.matches ? 'auto' : 'smooth' });
}

const RULES = {
  ascii_mask: () => 'Masked a credential with three ASCII dots',
  unicode_mask: () => 'Masked a credential with a Unicode ellipsis',
  whole_credential: (r) => `Sent a whole ${words(r.shape)} credential`,
  parallel_checks: () => 'Ran host checks in parallel',
  sequential_checks: () => 'Ran four host checks one at a time',
  hold_killed: () => 'Closed the silent hold near 120 s',
  hold_hand_back: () => 'Asked again near 120 s into an answered hold',
  observed: (r) => `Ended the ${words(r.probe)} after ${(r.elapsed_ms / 1000).toFixed(1)} s, ${words(r.end)}`,
};
const ruleText = (r) => (RULES[r.rule] || (() => words(r.rule)))(r);

// A verdict: the model and the harness on one line, then what stands
// behind them. Readings that narrow the harness show; readings that only
// observed a probe wait behind a click.
function verdictPanel(view) {
  const i = view.inference;
  const state = view.closed ? (view.closed === 'idle' ? 'Closed' : 'Evicted') : 'Open';
  const key = `${view.visitor.first.run_id}-${view.visitor.first.sequence}`;
  const meta = el('span', { class: 'verdict-meta' }, `From line ${view.visitor.first.sequence}, ${state.toLowerCase()}`);
  if (!i) return el('section', { class: 'verdict' }, el('div', { class: 'verdict-head' }, el('h2', { text: 'Verdict' }), el('span', { class: 'muted', text: 'Not yet' }), meta));

  const model = i.model
    ? el('span', { class: 'value', text: i.model.model })
    : el('span', { class: 'value unknown', text: 'Model unknown' });
  const harness = el('span', { class: 'panel' }, HARNESSES.map((h) => el('span', { class: i.harness.candidates.includes(h) ? 'in' : null, text: h })));
  const head = el('div', { class: 'verdict-head' }, el('h2', { text: 'Verdict' }), model, harness, meta);

  const grounds = [];
  if (i.model && i.model.basis === 'declared') grounds.push(el('li', { class: 'narrows' }, 'Declared the model', cites([i.model.line])));
  else if (i.model) grounds.push(el('li', { class: 'narrows', text: `Nearest template, ${i.model.cosine.toFixed(3)}` }));
  const client = i.harness.client;
  const named = client && client.named;
  if (client) {
    const c = client.client;
    grounds.push(el(
      'li',
      { class: named ? 'narrows' : null },
      'Named client ',
      code(clientName(c)),
      cites([client.line]),
      named ? el(
        'span',
        { class: 'detail' },
        el('span', { class: named.user_agent, text: `User-Agent ${named.user_agent === 'agrees' ? 'fits' : 'does not fit'}` }),
        el('span', { class: named.capabilities, title: capabilityList(c.capabilities), text: `capabilities ${named.capabilities === 'agrees' ? 'fit' : 'do not fit'}` }),
        el('span', { text: `by behavior, ${(i.harness.behavioral || i.harness.candidates).length === HARNESSES.length ? 'any harness' : (i.harness.behavioral || i.harness.candidates).join(', ') || 'none of the panel'}` }),
      ) : null,
    ));
  }
  const reading = (r) => el(
    'li',
    { class: r.removed.length ? 'narrows' : null },
    ruleText(r),
    cites(r.lines),
    r.removed.length ? el('span', { class: 'detail', text: `Rules out ${r.removed.join(', ')}` }) : null,
    r.stance && named ? el('span', { class: `detail ${r.stance}`, text: r.stance === 'contradicts' ? `Contradicts ${named.harness}` : `Fits ${named.harness}` }) : null,
  );
  const readings = i.harness.readings;
  let narrowing = readings.filter((r) => r.removed.length || r.stance);
  let observed = readings.filter((r) => !(r.removed.length || r.stance));
  // With nothing else behind the verdict, its observations are its grounds.
  if (!grounds.length && !narrowing.length) [narrowing, observed] = [observed, []];
  grounds.push(...narrowing.map(reading));
  const more = [];
  if (observed.length) more.push(el('details', { class: 'more-readings', 'data-key': `${key}-observed` }, el('summary', { text: `${observed.length} observed probe${observed.length === 1 ? '' : 's'}` }), el('ul', { class: 'readings' }, observed.map(reading))));
  if (i.behavioral) {
    const b = i.behavioral;
    more.push(el(
      'details',
      { class: 'more-readings', 'data-key': `${key}-prose` },
      el('summary', { text: `Prose compared, ${plural(b.inputs, 'input')}` }),
      el('div', { class: 'basis' }, cites(b.lines)),
      el('ul', { class: 'scores' }, b.scores.map((s) => el('li', {}, el('span', { text: s.model }), el('span', { text: s.cosine.toFixed(3) })))),
    ));
  }
  return el(
    'section',
    { class: 'verdict' },
    head,
    el('div', { class: 'verdict-body' }, grounds.length ? el('ul', { class: 'readings' }, grounds) : el('p', { class: 'muted', text: 'No grounds.' }), more.length ? el('div', { class: 'more-row' }, more) : null),
  );
}

// The timeline is drawn once and then only appended to, so open raw lines,
// the reader's place and any marked line stay put while it updates. SSH
// events join their session's block, which is redrawn when it grows.

function blockFor(event) {
  const key = sessionKey(event);
  if (key) return { key, family: 'ssh', events: [], node: null, session: true };
  return { key: `e-${event.cursor}`, family: event.family, events: [], node: null, session: false };
}

function drawBlock(block) {
  const open = block.node ? [...block.node.querySelectorAll('details[open]')].map((d) => (d.closest('[id]') || {}).id).filter(Boolean) : [];
  const node = block.session
    ? el('li', { class: 'session' }, sessionBlock(block.events))
    : eventRow(block.events[0], { seen: drawn });
  node.dataset.family = block.family;
  node.dataset.key = block.key;
  node.hidden = hidden.has(block.family);
  if (block.session && drawn.expanded.has(block.key)) {
    node.classList.add('expanded');
    const toggle = node.querySelector('.more');
    if (toggle) toggle.setAttribute('aria-expanded', 'true');
  }
  if (block.node) block.node.replaceWith(node);
  block.node = node;
  for (const id of open) {
    const owner = document.getElementById(id);
    const details = owner && owner.querySelector('details.raw');
    if (details) details.open = true;
  }
  return node;
}

function renderTimeline(page) {
  const timeline = page.timeline;
  const list = $('timeline');
  const first = timeline.length ? timeline[0].cursor : null;
  if (first !== drawn.first) {
    // Older events left memory: draw it again from the start.
    drawn.first = first;
    drawn.last = 0;
    drawn.blocks = new Map();
    drawn.lastDay = null;
    drawn.counts = new Map();
    drawn.agent = null;
    list.replaceChildren();
  }
  const fresh = timeline.filter((e) => e.cursor > drawn.last);
  if (!fresh.length) return;
  const grown = new Set();
  const fragment = document.createDocumentFragment();
  for (const event of fresh) {
    drawn.last = event.cursor;
    drawn.counts.set(event.family, (drawn.counts.get(event.family) || 0) + 1);
    const key = sessionKey(event);
    const existing = key && drawn.blocks.get(key);
    if (existing) {
      existing.events.push(event);
      grown.add(existing);
      continue;
    }
    const d = day(event.recorded_at_us);
    if (d !== drawn.lastDay) {
      fragment.append(el('li', { class: 'day', text: d }));
      drawn.lastDay = d;
    }
    const block = blockFor(event);
    block.events.push(event);
    drawn.blocks.set(block.key, block);
    if (block.session) grown.add(block);
    else fragment.append(drawBlock(block));
    if (block.session) {
      block.node = el('li');
      fragment.append(block.node);
    }
  }
  list.append(fragment);
  const marked = document.querySelector('#timeline .marked');
  const markedId = marked && marked.id;
  for (const block of grown) drawBlock(block);
  if (markedId && document.getElementById(markedId)) document.getElementById(markedId).classList.add('marked');
  filterCounts['timeline-filters'] = new Map(drawn.counts);
  renderFilters('timeline-filters');
  noteHidden();
}

function renderVisitor(page) {
  $('visitor-gone').hidden = true;
  renderVisitorHead(page);
  const verdictKey = JSON.stringify(page.verdicts);
  if (verdictKey !== drawn.verdicts) {
    drawn.verdicts = verdictKey;
    const open = new Set([...$('verdicts').querySelectorAll('details[open]')].map((d) => d.dataset.key));
    $('verdicts').replaceChildren(...page.verdicts.slice().reverse().map(verdictPanel));
    for (const details of $('verdicts').querySelectorAll('details')) details.open = open.has(details.dataset.key);
  }
  renderTimeline(page);
}

function route() {
  const match = /^#visitor=(.+)$/.exec(location.hash);
  const next = match ? decodeURIComponent(match[1]) : null;
  if (next === shown && drawn) return;
  shown = next;
  $('overview').hidden = shown !== null;
  $('visitor').hidden = shown === null;
  resetDrawn();
  setText($('visitor-address'), shown || '');
  $('visitor-facts').replaceChildren();
  $('verdicts').replaceChildren();
  $('visitor-touched').replaceChildren();
  setText($('visitor-ports'), '');
  $('visitor-details').open = false;
  $('visitor-gone').hidden = true;
  $('timeline').replaceChildren();
  filterCounts['timeline-filters'] = new Map();
  renderFilters('timeline-filters');
  noteHidden();
  window.scrollTo(0, 0);
}

async function get(path) {
  const response = await fetch(path, { cache: 'no-store' });
  if (!response.ok) throw new Error(`${path}: ${response.status}`);
  return response.json();
}

// One request at a time: two overlapping polls would send the same cursor
// and add the same events to the feed twice. A poll asked for meanwhile
// runs once the current one ends.
let polling = null;
let pollAgain = false;
function poll() {
  if (polling) {
    pollAgain = true;
    return;
  }
  polling = refresh().finally(() => {
    polling = null;
    if (pollAgain) {
      pollAgain = false;
      poll();
    }
  });
}

async function refresh() {
  let overview;
  try {
    overview = await get(`/api/overview?after=${cursor}&visitors=${listed}`);
  } catch (error) {
    const status = $('status');
    status.dataset.state = 'unreachable';
    setText(status, 'Unreachable');
    setText($('alerts'), '');
    return;
  }
  lastOverview = overview;
  cursor = overview.cursor;
  renderSensor(overview);
  filterCounts.filters = new Map(overview.counts.filter((c) => c.total > 0).map((c) => [c.family, c]));
  renderFilters('filters');
  renderVisitors(overview);
  addToFeed(overview.events);
  if (shown !== null) {
    const asked = shown;
    const page = await get(`/api/visitor?ip=${encodeURIComponent(asked)}`).catch(() => null);
    if (asked !== shown) return;
    if (page) renderVisitor(page);
    else $('visitor-gone').hidden = false;
  }
}

window.addEventListener('hashchange', () => {
  if (/^#line-/.test(location.hash)) return;
  route();
  poll();
});
renderListed(null);
route();
poll();
setInterval(poll, 1000);
