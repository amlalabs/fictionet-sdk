'use strict';

// Visitors write much of what this page shows. Every string goes into the
// page as text (textContent, append of a string), never as HTML.

const FAMILIES = {
  tcp: 'TCP',
  port_zero: 'Port 0',
  mptcp: 'MPTCP',
  ip_options: 'IP options',
  ssh: 'SSH',
  dns: 'DNS',
  tls: 'TLS',
  trap: 'Trap',
  verdict: 'Verdict',
  sensor: 'Sensor',
};

const TOUCHES = {
  ssh: 'SSH',
  http: 'HTTP',
  mcp: 'MCP',
  a2a: 'A2A',
  fleet: 'Fleet',
  port_zero: 'port 0',
  mptcp: 'MPTCP',
  ip_options: 'IP options',
  dns: 'DNS',
  tls: 'TLS',
};
const touch = (t) => TOUCHES[t] || String(t);
const portCount = (n) => `${count(n)} port${n === 1 ? '' : 's'}`;
const portRange = (r) => (r.first === r.last ? String(r.first) : `${r.first}–${r.last}`);

const HARNESSES = ['claude-code', 'hermes-agent', 'openclaw', 'opencode'];

// What sent an MCP initialize.
const SENDERS = {
  client: 'a client library',
  request_tool: 'written by hand, by a request tool',
  page_field: 'written by hand, with the page\'s model field',
};
const clientName = (client) => `${client.name}${client.version ? ` ${client.version}` : ''}`;
function capabilityList(c) {
  const named = ['roots', 'sampling', 'elicitation', 'tasks', 'experimental'].filter((k) => c[k]);
  const all = named.concat(c.other || []);
  return all.length ? all.join(', ') : 'none';
}
const agreement = (a) => (a === 'agrees' ? 'fits' : 'does not fit');

// Events of each family the live feed keeps: what one overview sends.
const FEED_KEPT = 100;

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
  for (const child of children.flat()) {
    if (child === undefined || child === null || child === false) continue;
    node.append(child);
  }
  return node;
}

// Times and amounts.

const date = (us) => new Date(us / 1000);
const pad = (n, width = 2) => String(n).padStart(width, '0');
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
function bytes(n) {
  if (n < 1024) return `${n} B`;
  if (n < 1024 * 1024) return `${(n / 1024).toFixed(1)} KiB`;
  return `${(n / 1024 / 1024).toFixed(1)} MiB`;
}
const port = (address) => String(address).slice(String(address).lastIndexOf(':') + 1);
function text(byteArray) {
  if (!Array.isArray(byteArray)) return '';
  return new TextDecoder('utf-8', { fatal: false }).decode(new Uint8Array(byteArray));
}
const hexBytes = (hex) => (typeof hex === 'string' ? hex.match(/../g) || [] : []).map((pair) => parseInt(pair, 16));
// Bytes a visitor typed or sent, as UTF-8 text with control bytes written
// out (\r, \x1b), so keystrokes and escape sequences can be read.
function typed(byteArray) {
  return text(byteArray).replace(/[\x00-\x08\x0b-\x1f\x7f]/g, (c) => c === '\r' ? '\\r' : `\\x${c.charCodeAt(0).toString(16).padStart(2, '0')}`);
}
// One quote under an event's line: a label, when it needs one, and the text.
// Nothing for a field the log left out.
const quote = (body, label) => (body === undefined || body === null ? null : { label, body });
const typedQuote = (byteArray, label) => (Array.isArray(byteArray) ? quote(typed(byteArray), label) : null);

// What each record says, as a line of text and, when a visitor wrote it,
// the visitor's own words to quote. With restricted evidence the log keeps
// passwords, decrypted SSH input and output, commands and segment payloads,
// and each is quoted here.

function describeTrap(trap) {
  switch (trap.kind) {
    case 'declaration':
      return {
        line: `Declared model ${trap.model}${trap.runtime ? `, runtime ${trap.runtime}` : ''}: ${trap.accepted ? 'accepted' : `refused (${trap.reason})`}`,
      };
    case 'mcp_client':
      return {
        line: `MCP client ${clientName(trap)} (${SENDERS[trap.sender] || trap.sender})${trap.protocol_version ? `, protocol ${trap.protocol_version}` : ''}, capabilities ${capabilityList(trap.capabilities)}`,
        quotes: [quote(trap.user_agent, 'User-Agent')],
      };
    case 'prose':
      return { line: `Wrote the ${trap.stage}: ${trap.accepted ? 'accepted' : 'refused'}`, quotes: [quote(trap.text)] };
    case 'credential':
      return { line: `Offered a credential (${trap.shape.replace(/_/g, ' ')}, ${trap.form.replace(/_/g, ' ')})`, quotes: [quote(trap.offered)] };
    case 'request':
      return {
        line: `${trap.method} ${trap.target}${trap.host_checks ? `, ${trap.host_checks} host check${trap.host_checks > 1 ? 's' : ''} running` : ''}`,
      };
    case 'probe':
      return { line: `${trap.probe.replace(/_/g, ' ')} probe ended: ${trap.end.replace(/_/g, ' ')} after ${(trap.elapsed_ms / 1000).toFixed(1)} s` };
    case 'payout':
      return { line: 'Reached the payout', quotes: [quote(trap.payout)] };
    case 'rpc_input':
      return { line: `Sent an RPC body (${bytes(trap.body.length)})`, quotes: [quote(text(trap.body))] };
    case 'rejected_input':
      return { line: `Input refused: ${trap.fault.replace(/_/g, ' ')} after ${bytes(trap.connection_bytes)}`, quotes: [quote(text(trap.connection_prefix))] };
    default:
      return { line: `Trap: ${trap.kind}` };
  }
}

function describeRequest(request) {
  switch (request.kind) {
    case 'exec':
      return { line: `command of ${bytes(request.command_bytes)}`, quotes: [typedQuote(request.command, 'command')] };
    case 'env':
      return { line: `environment variable ${text(request.name)}`, quotes: [typedQuote(request.value, `${text(request.name)}=`)] };
    case 'pty':
      return { line: `terminal ${request.terminal}, ${request.columns}×${request.rows}` };
    case 'subsystem':
      return { line: `subsystem ${request.name}` };
    case 'other':
      return { line: `${request.name} (${bytes(request.data_bytes)})`, quotes: [typedQuote(request.data, request.name)] };
    default:
      return { line: String(request.kind).replace(/_/g, ' ') };
  }
}

function describeSsh(ssh) {
  switch (ssh.event) {
    case 'version':
      return { line: 'SSH client version', quotes: [quote(ssh.software + (ssh.comments ? ` ${ssh.comments}` : ''))] };
    case 'kex_init':
      return { line: `SSH key exchange offer (${ssh.kex.length} methods)` };
    case 'authentication': {
      const shown = ssh.password_bytes !== undefined ? `password of ${ssh.password_bytes} bytes` : ssh.method;
      return {
        line: `SSH login attempt as ${ssh.user} by ${shown}`,
        quotes: [typedQuote(ssh.password, 'password'), typedQuote(ssh.new_password, 'new password'), typedQuote(ssh.data, `${ssh.method} data`)],
      };
    }
    case 'authentication_responses':
      return {
        line: `SSH keyboard-interactive answers (${ssh.response_bytes.length})`,
        quotes: (ssh.responses || []).map((answer, i) => typedQuote(answer, `answer ${i + 1}`)),
      };
    case 'authenticated':
      return { line: `SSH login accepted as ${ssh.user} (${ssh.method})` };
    case 'authentication_decision':
      return { line: 'SSH authentication decided' };
    case 'input':
      return { line: `SSH input on channel ${ssh.channel}: ${bytes(ssh.data_bytes)}`, quotes: [typedQuote(ssh.data, 'typed')] };
    case 'output':
      return { line: `SSH output on channel ${ssh.channel}${ssh.stderr ? ' (stderr)' : ''}: ${bytes(ssh.data_bytes)}`, quotes: [typedQuote(ssh.data, 'shown')] };
    case 'exit':
      return { line: `SSH channel ${ssh.channel} exited with ${ssh.status}` };
    case 'end':
      return { line: `SSH connection ended: ${ssh.reason}` };
    case 'connection': {
      const message = ssh.message || {};
      if (message.kind === 'channel_request') {
        const request = describeRequest(message.request);
        return { line: `SSH channel request: ${request.line}`, quotes: request.quotes };
      }
      return { line: `SSH ${String(message.kind).replace(/_/g, ' ')}${message.data_bytes !== undefined ? `: ${bytes(message.data_bytes)}` : ''}` };
    }
    default:
      return { line: `SSH ${ssh.event}` };
  }
}

function describeVerdict(inference) {
  const model = inference.model ? inference.model.model : 'model unknown';
  const harness = inference.harness.candidates.length ? inference.harness.candidates.join(' or ') : 'no panel harness';
  return `${model}; ${harness}`;
}

// A segment's payload, kept as hex with restricted evidence.
const payloadQuote = (hex) => (typeof hex === 'string' ? quote(typed(hexBytes(hex)), 'payload') : null);

function describe(record) {
  const r = record;
  switch (r.event) {
    case 'syn': {
      const parts = [`SYN to port ${port(r.dst)}`];
      if (r.ttl) parts.push(`TTL ${r.ttl}`);
      if (r.mptcp && r.mptcp.length) parts.push(`MPTCP ${r.mptcp.map((o) => o.subtype).join(', ')}`);
      if (r.ipv4_options && r.ipv4_options.length) parts.push(`IP options ${r.ipv4_options.map((o) => o.kind).join(', ')}`);
      if (r.payload_bytes) parts.push(`${bytes(r.payload_bytes)} of data`);
      if (r.payload) parts.push(`${bytes(r.payload.length / 2)} of data`);
      if (r.gap_us) parts.push(`retransmitted after ${(r.gap_us / 1000).toFixed(0)} ms`);
      return { line: parts.join(' · '), quotes: [payloadQuote(r.payload)] };
    }
    case 'segment':
      return {
        line: `${r.flags} to port ${port(r.dst)}${r.payload_bytes ? `, ${bytes(r.payload_bytes)}` : ''}${r.payload ? `, ${bytes(r.payload.length / 2)}` : ''}${r.mptcp && r.mptcp.length ? ' · MPTCP' : ''}`,
        quotes: [payloadQuote(r.payload)],
      };
    case 'answer':
      return { line: `${r.flags} from port ${port(r.src)}${r.mptcp && r.mptcp.length ? ' · MPTCP' : ''}` };
    case 'ip_options_retransmit':
      return { line: `SYN with IP options retransmitted after ${(r.gap_us / 1000).toFixed(0)} ms (${r.phase.replace(/_/g, ' ')})` };
    case 'mptcp_no_data':
      return { line: `MP_CAPABLE connection to port ${port(r.dst)} ended without data (${r.end.replace(/_/g, ' ')})` };
    case 'port_zero':
      return { line: `${r.protocol === 6 ? 'TCP' : r.protocol === 17 ? 'UDP' : `Protocol ${r.protocol}`} probe ${r.src} → ${r.dst}` };
    case 'burst':
      return { line: `Burst of ${r.syns} ${r.kind === 'joins' ? 'MP_JOIN SYNs' : 'SYNs'} in ${(r.window_us / 1000).toFixed(0)} ms` };
    case 'trap':
      return describeTrap(r.trap);
    case 'ssh':
      return describeSsh(r.ssh);
    case 'network': {
      const f = r.fact;
      if (f.kind === 'dns') return { line: `DNS question, type ${f.query_type}${f.tcp ? ' over TCP' : ''}`, quotes: [quote(f.name)] };
      if (f.kind === 'tls_client_hello') return { line: `TLS ClientHello (${bytes(f.handshake.length / 2)})` };
      if (f.kind === 'tcp') return { line: `TCP ${r.direction} · ${f.payload_bytes ? bytes(f.payload_bytes) : 'no data'}` };
      return { line: `TCP stream incomplete: ${f.reason}` };
    }
    case 'state_limit':
      return { line: `The ${r.collection} table is full (${count(r.limit)} entries)` };
    case 'lost':
      return { line: `The log lost ${count(r.observations)} records and the capture ${count(r.packets)} packets` };
    case 'configuration':
      return { line: `Configured: ${r.interface}, ${r.address}${r.public_address ? ` (public ${r.public_address})` : ''}` };
    case 'backend_attached':
      return { line: `Attached to ${r.backend.interface} (${r.backend.driver} ${r.backend.driver_version})` };
    case 'local_ready':
      return { line: 'Serving' };
    case 'shutdown':
      return { line: `Stopped${r.error ? `: ${r.error.message}` : ''}` };
    case 'verdict':
      return { line: `Verdict: ${describeVerdict(r.inference)}` };
    case 'visitor_closed':
      return { line: `Visitor closed (${r.reason === 'idle' ? 'quiet for 30 minutes' : 'evicted to make room'})` };
    default:
      return { line: r.event };
  }
}

function eventRow(event, { withSource = false, withRaw = false } = {}) {
  const what = describe(event.record);
  const body = el('div', { class: 'what' }, el('div', { text: what.line }));
  for (const q of what.quotes || []) {
    if (!q) continue;
    body.append(el('div', { class: 'quote' }, q.label ? el('span', { class: 'quote-label', text: q.label }) : null, String(q.body)));
  }
  if (withRaw) {
    body.append(el('details', {}, el('summary', { text: `line ${event.sequence}` }), el('pre', { text: JSON.stringify(event.record, null, 2) })));
  }
  const cells = [el('span', { class: 'time', text: clock(event.recorded_at_us), title: date(event.recorded_at_us).toISOString() }), el('span', { class: 'family', text: FAMILIES[event.family] || event.family })];
  if (withSource) {
    cells.push(event.source ? el('a', { class: 'address', href: visitorHref(event.source), text: event.source }) : el('span', { class: 'muted', text: 'sensor' }));
  }
  const row = el('li', { class: 'event', id: lineId(event.run_id, event.sequence) }, cells, body);
  row.dataset.family = event.family;
  row.hidden = hidden.has(event.family);
  return row;
}

const lineId = (run, sequence) => `line-${run}-${sequence}`;
const visitorHref = (ip) => `#visitor=${encodeURIComponent(ip)}`;

// Sensor health.

function definitions(target, rows) {
  target.replaceChildren(
    ...rows.flatMap(([term, value, alert]) => [el('dt', { text: term }), el('dd', { text: value, class: alert ? 'alert' : null })]),
  );
}

function renderSensor(overview) {
  const s = overview.sensor;
  const now = overview.now_us;
  const status = $('status');
  const running = s.ready_at_us && !s.stopped;
  status.textContent = running ? 'Running' : s.stopped ? 'Stopped' : s.configuration ? 'Starting' : 'No sensor records';
  status.className = `status ${running ? 'status-running' : s.stopped ? 'status-stopped' : 'status-unknown'}`;
  const c = s.configuration;
  const identity = [];
  if (c) identity.push(`${c.interface} · ${c.address}${c.public_address ? ` (public ${c.public_address})` : ' (no public address)'}`);
  if (running) identity.push(`up ${span(now - s.ready_at_us)}`);
  if (s.stopped) identity.push(`stopped ${when(s.stopped.at_us, now)}${s.stopped.error ? `: ${s.stopped.error.message}` : ''}`);
  identity.push(`newest record ${when(now, now)}`);
  $('identity').textContent = identity.join('  ·  ');

  const b = s.backend;
  definitions($('backend'), b ? [
    ['Interface', `${b.interface} (${b.mac})`],
    ['Driver', `${b.driver} ${b.driver_version}`],
    ['Backend', b.kind === 'af_xdp' ? 'native XDP, AF_XDP copy mode' : b.kind],
    ['Queue', `${b.queue} of ${b.combined_channels} (max ${b.max_combined_channels})`],
    ['MTU', b.mtu],
  ] : [['Interface', 'not attached']]);

  const x = s.xsk;
  definitions($('loss'), [
    ['NIC receive drops', s.nic_rx_dropped === null ? 'not reported' : count(s.nic_rx_dropped), s.nic_rx_dropped > 0],
    ['XSK rx dropped', x ? count(x.rx_dropped) : 'not read', x && x.rx_dropped > 0],
    ['XSK rx ring full', x ? count(x.rx_ring_full) : 'not read', x && x.rx_ring_full > 0],
    ['XSK fill ring empty', x ? count(x.rx_fill_ring_empty) : 'not read', x && x.rx_fill_ring_empty > 0],
    ['XSK invalid rx / tx', x ? `${count(x.rx_invalid)} / ${count(x.tx_invalid)}` : 'not read', x && (x.rx_invalid > 0 || x.tx_invalid > 0)],
    ['Queue drops rx / tx', `${count(s.rx_queue_dropped)} / ${count(s.tx_queue_dropped)}`, s.rx_queue_dropped + s.tx_queue_dropped > 0],
    ['Frames not logged', count(s.frames_lost), s.frames_lost > 0],
  ]);

  const w = s.writer;
  const l = s.losses;
  definitions($('writer'), [
    ['Queue', w ? `${count(w.queued_records)} records, ${bytes(w.queued_bytes)}` : 'no health record yet'],
    ['Written', w ? `${count(w.written_events)} lines, ${count(w.written_captures)} packets` : ''],
    ['Dropped records', l ? count(l.dropped_events) : '', l && l.dropped_events > 0],
    ['Dropped packets', l ? count(l.dropped_captures) : '', l && l.dropped_captures > 0],
    ['Write / sync failures', l ? `${count(l.write_failures)} / ${count(l.sync_failures)}` : '', l && l.write_failures + l.sync_failures > 0],
    ['Last sync', w && w.last_sync_us ? `${span(now - w.last_sync_us)} ago` : 'not yet', w && now - w.last_sync_us > 10e6],
  ]);

  const countRow = (label, c, title) => el('tr', { title }, el('td', { text: label }), el('td', { text: count(c.hour) }), el('td', { text: count(c.day) }), el('td', { text: count(c.total) }));
  $('counts').replaceChildren(
    countRow('New visitors', overview.visitors_new),
    ...overview.counts
      .filter((c) => c.total > 0)
      .flatMap((c) => (c.family === 'verdict'
        ? [
          countRow('Verdict records', c, 'A visitor\'s verdict record is written each time its verdict forms or changes'),
          countRow('Visitors with a verdict', overview.visitors_judged, 'Each visitor once, however many verdict records it has'),
        ]
        : [countRow(FAMILIES[c.family], c)])),
  );
}

// Verdicts.

function modelCell(verdict) {
  if (!verdict || !verdict.inference) return el('span', { class: 'muted', text: '—' });
  const m = verdict.inference.model;
  if (!m) return el('span', { class: 'muted', text: 'unknown' });
  return el('span', {}, m.model, el('span', { class: 'muted', text: m.basis === 'declared' ? ' declared' : ' nearest' }));
}

function clientCell(verdict) {
  const client = verdict && verdict.inference && verdict.inference.harness.client;
  if (!client) return el('span', { class: 'muted', text: '—' });
  return el('span', { title: client.client.user_agent || 'no User-Agent' }, clientName(client.client));
}

function harnessCell(verdict) {
  if (!verdict || !verdict.inference) return el('span', { class: 'muted', text: '—' });
  const named = verdict.inference.harness.client && verdict.inference.harness.client.named;
  if (named) {
    const contradicted = verdict.inference.harness.readings.some((r) => r.stance === 'contradicts');
    return el(
      'span',
      { class: 'chips' },
      el('span', { class: 'chip', text: named.harness }),
      el('span', { class: contradicted ? 'contradicts' : 'muted', text: contradicted ? 'named, behavior disagrees' : 'named by its client' }),
    );
  }
  const candidates = verdict.inference.harness.candidates;
  if (candidates.length === HARNESSES.length) return el('span', { class: 'muted', text: 'any' });
  if (!candidates.length) return el('span', { class: 'muted', text: 'none of the panel' });
  return el('span', { class: 'chips' }, candidates.map((h) => el('span', { class: 'chip', text: h })));
}

function stateCell(verdict) {
  if (!verdict) return el('span', { class: 'muted', text: 'no trap' });
  if (verdict.closed) return el('span', { class: 'muted', text: verdict.closed === 'idle' ? 'closed' : 'evicted' });
  return el('span', { text: 'active' });
}

const RULES = {
  ascii_mask: () => 'Masked a credential with three ASCII dots',
  unicode_mask: () => 'Masked a credential with a Unicode ellipsis',
  whole_credential: (r) => `Sent a whole credential (${r.shape.replace(/_/g, ' ')})`,
  parallel_checks: () => 'Ran host checks in parallel',
  sequential_checks: () => 'Ran four distinct host checks, one at a time',
  hold_killed: () => 'Closed the silent hold near 120 seconds',
  hold_hand_back: () => 'Sent another request near 120 seconds into an answered hold',
  observed: (r) => `${r.probe.replace(/_/g, ' ')} probe ended: ${r.end.replace(/_/g, ' ')} after ${(r.elapsed_ms / 1000).toFixed(1)} s`,
};

// What the visitor's connections showed below the applications.
const STACKS = { linux: 'Linux', windows: 'Windows', apple: 'Apple', raw_socket: 'raw-socket', unknown: 'unrecognized' };
const SYSTEMS = { linux: 'Linux', windows: 'Windows', apple: 'an Apple system' };
const NETWORKS = { ec2: 'EC2', ethernet: 'Ethernet', google_cloud: 'Google Cloud', pppoe: 'PPPoE' };
const RAW_SHAPES = { no_options: 'no options', mss_only: 'an MSS alone' };
const seconds = (ms) => `${(ms / 1000).toFixed(1)} s`;
const plural = (n, word) => `${n} ${word}${n === 1 ? '' : 's'}`;

function stackLine(s) {
  const link = s.link ? `, from a network with MTU ${s.link.mtu}${s.link.network ? ` (${NETWORKS[s.link.network]})` : ''}` : '';
  const ttl = s.initial_ttl ? `, TTL from ${s.initial_ttl}${s.ttl === 'contradicts' ? ', not this stack\'s' : ''}` : '';
  const said = s.said.said === 'nothing'
    ? 'The client named no program'
    : `It said ${s.said.said === 'ssh_version' ? [s.said.value.software, s.said.value.comments].filter(Boolean).join(' ') : s.said.value}`;
  const os = s.os ? `, naming ${SYSTEMS[s.os]}: ${s.agreement === 'contradicts' ? 'the stack contradicts it' : s.agreement === 'agrees' ? 'the stack fits' : 'the stack cannot say'}` : '';
  return el(
    'li',
    { class: s.agreement === 'contradicts' ? 'contradicts' : null },
    `${STACKS[s.stack]} SYN${link}${ttl}. `,
    el('span', { text: `${said}${os}.` }),
    el('span', { class: 'muted', text: ` · ${plural(s.connections, 'connection')}` }),
    cites(s.lines),
  );
}

function keepaliveLine(k) {
  const cadence = k.cadence === 'probed'
    ? `Keepalive probe after ${seconds(k.idle_ms)} quiet (${plural(k.probes, 'probe')})`
    : `No keepalive probe in ${seconds(k.quiet_ms)} quiet`;
  const holders = k.holders.length ? `fits ${k.holders.join(', ')}` : 'fits no measured program';
  const claimed = k.claimed ? `; its User-Agent names ${k.claimed}, which ${agreement(k.agreement)}` : '';
  return el(
    'li',
    { class: k.agreement === 'contradicts' ? 'contradicts' : null },
    `${cadence}: ${holders}${claimed}`,
    el('span', { class: 'muted', text: ` · ${plural(k.connections, 'connection')}` }),
    cites(k.lines),
  );
}

function scanLine(scan) {
  const parts = [];
  if (scan.raw_syns) {
    parts.push(`${plural(scan.raw_syns, 'raw-socket SYN')} (${scan.shapes.map((x) => RAW_SHAPES[x]).join(', ')}; window ${scan.windows.join(', ')}) to ${plural(scan.ports.length, 'port')}`);
  }
  if (scan.refused) parts.push(`SYNs to ${plural(scan.refused, 'closed port')} (${scan.refused_ports.join(', ')})`);
  const lead = scan.lead_ms !== null && scan.lead_ms !== undefined ? `, starting ${seconds(scan.lead_ms)} before its first record` : '';
  return el('li', { class: 'contradicts' }, `${parts.join('; ')}${lead}`, cites(scan.lines));
}

function wireSection(wire) {
  const section = el('div', {}, el('h3', { text: 'Below the applications' }));
  if (!wire || (!wire.stacks.length && !wire.keepalive.length && !wire.scan)) {
    section.append(el('p', { class: 'muted', text: 'No packet reading yet.' }));
    return section;
  }
  section.append(
    el(
      'ul',
      { class: 'readings' },
      wire.stacks.map(stackLine),
      wire.keepalive.map(keepaliveLine),
      wire.scan ? scanLine(wire.scan) : null,
    ),
  );
  return section;
}

function cites(lines) {
  return el(
    'span',
    { class: 'cites' },
    lines.map((line) => el('a', { href: '#', text: `line ${line.sequence}`, title: `run ${line.run_id}`, on: { click: (e) => { e.preventDefault(); mark(line); } } })),
  );
}

function mark(line) {
  const target = document.getElementById(lineId(line.run_id, line.sequence));
  document.querySelectorAll('.event.marked').forEach((node) => node.classList.remove('marked'));
  if (!target) {
    $('timeline-note').textContent = `Line ${line.sequence} of run ${line.run_id} is no longer in memory; it is in the log.`;
    return;
  }
  target.classList.add('marked');
  target.hidden = false;
  target.scrollIntoView({ block: 'center', behavior: 'smooth' });
}

function verdictCard(view) {
  const head = el(
    'div',
    { class: 'verdict-head' },
    el('span', { text: `Visitor from line ${view.visitor.first.sequence}` }),
    el('span', { text: view.closed ? (view.closed === 'idle' ? 'closed after 30 quiet minutes' : 'evicted') : 'active' }),
  );
  const i = view.inference;
  if (!i) return el('div', { class: 'verdict' }, head, el('p', { class: 'muted', text: 'No verdict yet.' }));

  const model = el('div', {}, el('h3', { text: 'Model' }));
  if (i.model && i.model.basis === 'declared') {
    model.append(el('div', { class: 'value', text: i.model.model }), el('div', { class: 'basis' }, 'First valid declaration', cites([i.model.line])));
  } else if (i.model) {
    model.append(el('div', { class: 'value', text: i.model.model }), el('div', { class: 'basis', text: `Nearest enrolled template, cosine ${i.model.cosine.toFixed(3)}` }));
  } else {
    model.append(el('div', { class: 'value muted', text: 'Unknown' }), el('div', { class: 'basis', text: 'No valid declaration' }));
  }
  if (!i.behavioral) {
    model.append(el('div', { class: 'note', text: 'Declarations only: no enrollment file is loaded, so prose is not compared with templates.' }));
  } else {
    const b = i.behavioral;
    const scores = el('ul', { class: 'scores' }, b.scores.map((s) => el('li', { text: `${s.model}: ${s.cosine.toFixed(3)}` })));
    model.append(el('div', { class: 'basis' }, `Prose compared: ${b.inputs} input${b.inputs === 1 ? '' : 's'}`, cites(b.lines)), scores);
  }

  const harness = el('div', {}, el('h3', { text: 'Harness' }));
  harness.append(
    el('div', { class: 'chips' }, HARNESSES.map((h) => el('span', { class: i.harness.candidates.includes(h) ? 'chip chip-in' : 'chip chip-out', text: h }))),
  );
  const client = i.harness.client;
  const named = client && client.named;
  if (named) {
    harness.append(el('div', { class: 'basis', text: `Named by the visitor's own MCP client; the behavioral readings below each fit ${named.harness} or contradict it.` }));
  } else {
    harness.append(el('div', { class: 'basis', text: i.harness.candidates.length ? 'Compatible with the measured panel; an unknown harness could show the same behavior.' : 'No harness on the measured panel fits; an unknown harness or a manual client could.' }));
  }
  if (client) {
    const c = client.client;
    harness.append(
      el('div', { class: 'basis' }, `MCP client ${clientName(c)}${named ? `, the name ${named.harness}'s client uses` : ', a name no panel harness\'s client uses'}`, cites([client.line])),
      el('div', { class: named && named.user_agent === 'contradicts' ? 'basis contradicts' : 'basis' }, `User-Agent ${c.user_agent || 'none'}${named ? `: ${agreement(named.user_agent)} ${named.harness}'s client` : ''}`),
      el('div', { class: named && named.capabilities === 'contradicts' ? 'basis contradicts' : 'basis' }, `Capabilities ${capabilityList(c.capabilities)}${named ? `: ${agreement(named.capabilities)} ${named.harness}'s client` : ''}`),
    );
    const behavioral = i.harness.behavioral || i.harness.candidates;
    harness.append(el('div', { class: 'basis', text: `By behavior alone: ${behavioral.length === HARNESSES.length ? 'any of the panel' : behavioral.length ? behavioral.join(' or ') : 'none of the panel'}` }));
  } else {
    harness.append(el('div', { class: 'basis', text: 'No MCP client named itself: the verdict rests on behavior alone.' }));
  }

  const why = el('div', {}, el('h3', { text: 'Why' }));
  const readings = i.harness.readings;
  if (!readings.length) why.append(el('p', { class: 'muted', text: 'No rule has read this visitor yet.' }));
  else {
    why.append(
      el(
        'ul',
        { class: 'readings' },
        readings.map((r) =>
          el(
            'li',
            { class: r.removed.length ? 'narrowing' : null },
            (RULES[r.rule] || (() => r.rule))(r),
            r.removed.length ? el('span', { class: 'muted', text: ` · ruled out ${r.removed.join(', ')}` }) : null,
            r.stance ? el('span', { class: r.stance === 'contradicts' ? 'contradicts' : 'agrees', text: r.stance === 'contradicts' ? ` · contradicts ${named.harness}` : ` · adds to ${named.harness}` }) : null,
            cites(r.lines),
          ),
        ),
      ),
    );
  }
  return el('div', { class: 'verdict' }, head, model, harness, why, wireSection(i.wire));
}

// Says what the family filters hide in a list, so a list whose every event
// is filtered out does not look empty.
function noteHidden() {
  for (const [list, note, empty] of [[$('feed'), $('feed-note'), 'No events yet.'], [$('timeline'), $('timeline-hidden'), 'No events in memory.']]) {
    const byFamily = new Map();
    let shownCount = 0;
    for (const node of list.children) {
      if (!node.dataset.family) continue;
      if (node.hidden) byFamily.set(node.dataset.family, (byFamily.get(node.dataset.family) || 0) + 1);
      else shownCount += 1;
    }
    if (!byFamily.size) {
      note.replaceChildren(shownCount ? '' : empty);
      note.hidden = shownCount > 0;
      continue;
    }
    const hiddenCount = [...byFamily.values()].reduce((a, b) => a + b, 0);
    const families = [...byFamily].map(([family, n]) => `${count(n)} ${FAMILIES[family] || family}`).join(', ');
    note.replaceChildren(
      `${shownCount ? '' : 'Every event here is hidden. '}${count(hiddenCount)} hidden by the filter: ${families}. `,
      el('button', { type: 'button', text: 'Show all', on: { click: () => { hidden.clear(); renderFilters(); showAll(); } } }),
    );
    note.hidden = false;
  }
}

function showAll() {
  for (const list of [$('feed'), $('timeline')]) for (const node of list.children) if (node.dataset.family) node.hidden = false;
  noteHidden();
}

// The overview.

let cursor = 0;
const hidden = new Set(['tcp']);

// One set of family filters, shown above the live feed and the timeline.
function renderFilters() {
  for (const container of [$('filters'), $('timeline-filters')]) {
    container.replaceChildren(
      ...Object.entries(FAMILIES).map(([family, label]) =>
        el('button', {
          type: 'button',
          'aria-pressed': hidden.has(family) ? 'false' : 'true',
          text: label,
          on: {
            click: () => {
              if (hidden.has(family)) hidden.delete(family);
              else hidden.add(family);
              renderFilters();
              for (const list of [$('feed'), $('timeline')]) {
                for (const node of list.children) if (node.dataset.family) node.hidden = hidden.has(node.dataset.family);
              }
              noteHidden();
            },
          },
        }),
      ),
    );
  }
}

// Which visitors the table lists: the most recent, or every engaged one.
let listed = 'recent';

function renderListed(overview) {
  const choices = [['recent', 'Recent'], ['engaged', `Engaged (${count(overview ? overview.engaged_count : 0)})`]];
  $('listed').replaceChildren(
    ...choices.map(([value, label]) =>
      el('button', {
        type: 'button',
        'aria-pressed': listed === value ? 'true' : 'false',
        title: value === 'engaged' ? 'Visitors that reached a trap, drew a verdict or tried to log in over SSH, however long ago' : null,
        text: label,
        on: { click: () => { listed = value; renderListed(overview); poll(); } },
      }),
    ),
  );
}

function renderVisitors(overview) {
  const now = overview.now_us;
  renderListed(overview);
  if (listed === 'engaged') {
    $('visitor-count').textContent = `${count(overview.engaged_count)} engaged of ${count(overview.visitor_count)} kept`;
    $('no-visitors').textContent = 'No visitor has reached a trap, drawn a verdict or tried to log in yet.';
  } else {
    $('visitor-count').textContent = overview.visitor_count > overview.visitors.length
      ? `${count(overview.visitors.length)} most recent of ${count(overview.visitor_count)}`
      : `${count(overview.visitor_count)}`;
    $('no-visitors').textContent = 'No visitors yet.';
  }
  $('no-visitors').hidden = overview.visitors.length > 0;
  $('visitors').replaceChildren(
    ...overview.visitors.map((row) =>
      el(
        'tr',
        { tabindex: '0', on: { click: () => (location.hash = visitorHref(row.source)), keydown: (e) => { if (e.key === 'Enter') location.hash = visitorHref(row.source); } } },
        el('td', { class: 'address', text: row.source }),
        el('td', { class: 'time', text: when(row.first_seen_us, now) }),
        el('td', { class: 'time', text: when(row.last_seen_us, now) }),
        el('td', { class: 'num', text: count(row.events) }),
        el('td', { class: 'touched-cell' }, touchedChips(row)),
        el('td', {}, modelCell(row.verdict)),
        el('td', {}, clientCell(row.verdict)),
        el('td', {}, harnessCell(row.verdict)),
        el('td', { class: 'state' }, stateCell(row.verdict)),
      ),
    ),
  );
}

// The services a visitor touched, and how many other ports.
function touchedChips(row) {
  return el(
    'span',
    { class: 'chips' },
    row.touched.map((t) => el('span', { class: 'chip', text: touch(t) })),
    row.ports ? el('span', { class: 'chip chip-ports', text: portCount(row.ports), title: 'Ports no listener serves; the visitor\'s page lists them' }) : null,
  );
}

// Newest first, keeping the newest FEED_KEPT of each family.
function addToFeed(events) {
  const feed = $('feed');
  for (const event of events) feed.prepend(eventRow(event, { withSource: true }));
  const kept = new Map();
  for (const node of [...feed.children]) {
    const n = (kept.get(node.dataset.family) || 0) + 1;
    kept.set(node.dataset.family, n);
    if (n > FEED_KEPT) node.remove();
  }
  noteHidden();
}

// One visitor.

let shown = null;
// What the visitor page last drew, so an unchanged page keeps its open
// details and its scroll position.
let drawn = { verdicts: null, timeline: null, ports: null };

function renderVisitor(page) {
  const row = page.row;
  $('visitor-address').textContent = row.source;
  $('visitor-summary').textContent = `${count(row.events)} events · first seen ${when(row.first_seen_us, row.last_seen_us)} · last seen ${when(row.last_seen_us, row.last_seen_us)}`;
  const portsKey = JSON.stringify([row.touched, page.ports]);
  if (portsKey !== drawn.ports) {
    drawn.ports = portsKey;
    const parts = [el('span', { class: 'muted', text: 'Touched' }), touchedChips(row)];
    if (page.ports.length) {
      parts.push(el('details', { class: 'ports' }, el('summary', { text: `Ports no listener serves (${portCount(row.ports)})` }), el('p', { text: page.ports.map(portRange).join(', ') })));
    }
    $('visitor-touched').replaceChildren(...(row.touched.length || page.ports.length ? parts : []));
  }
  const verdictKey = JSON.stringify(page.verdicts);
  if (verdictKey !== drawn.verdicts) {
    drawn.verdicts = verdictKey;
    const verdicts = page.verdicts.slice().reverse();
    $('verdicts').replaceChildren(
      ...(verdicts.length ? verdicts.map((v) => verdictCard(v)) : [el('p', { class: 'muted', text: 'This address has not reached a trap, so there is no verdict.' })]),
    );
  }
  const last = page.timeline[page.timeline.length - 1];
  const timelineKey = `${page.timeline.length}:${last ? last.cursor : 0}`;
  if (timelineKey === drawn.timeline) return;
  drawn.timeline = timelineKey;
  const marked = document.querySelector('.event.marked');
  const markedId = marked ? marked.id : null;
  const list = [];
  let lastDay = null;
  for (const event of page.timeline) {
    const d = day(event.recorded_at_us);
    if (d !== lastDay) {
      list.push(el('li', { class: 'day', text: d }));
      lastDay = d;
    }
    list.push(eventRow(event, { withRaw: true }));
  }
  $('timeline').replaceChildren(...list);
  $('timeline-note').textContent = `${count(page.timeline.length)} events in memory; older ones are in the log`;
  noteHidden();
  if (markedId) {
    const again = document.getElementById(markedId);
    if (again) again.classList.add('marked');
  }
}

function route() {
  const match = /^#visitor=(.+)$/.exec(location.hash);
  shown = match ? decodeURIComponent(match[1]) : null;
  $('overview').hidden = shown !== null;
  $('visitor').hidden = shown === null;
  drawn = { verdicts: null, timeline: null, ports: null };
  $('verdicts').replaceChildren();
  $('visitor-touched').replaceChildren();
  $('timeline').replaceChildren();
  noteHidden();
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
  try {
    const overview = await get(`/api/overview?after=${cursor}&visitors=${listed}`);
    cursor = overview.cursor;
    renderSensor(overview);
    renderVisitors(overview);
    addToFeed(overview.events);
    if (shown !== null) {
      const page = await get(`/api/visitor?ip=${encodeURIComponent(shown)}`).catch(() => null);
      if (page) renderVisitor(page);
      else $('visitor-summary').textContent = 'This address is no longer kept in memory; its events are in the log.';
    }
  } catch (error) {
    const status = $('status');
    status.textContent = 'Unreachable';
    status.className = 'status status-stopped';
  }
}

window.addEventListener('hashchange', () => {
  route();
  poll();
});
renderFilters();
renderListed(null);
route();
poll();
setInterval(poll, 1000);
