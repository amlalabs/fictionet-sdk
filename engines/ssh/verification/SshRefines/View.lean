import FictionetEngineSsh
import SshCapacity
import SshRefines.Ring

/-! # The translated state as the spec's state

`view m c s` is the `SshSpec.State` a translated engine state `s` stands for,
given the meaning `m` of the world's values (its buffers, numbers, key
materials and account store) and the spec configuration `c`. Rings and
ordered lists are read as the lists they hold; every other field converts
one to one. `Wf s` says every ring and list in `s` holds the list it is read
as, so the ring lemmas apply. `Agrees st c` says the engine's numeric
settings are the configuration's numbers.

`Laws` states what each world method used by the proved steps computes, as
the configuration's function; these are the contract traits' meanings. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs

/-- The meaning of the world's values. -/
structure Model (B N M A : Type) where
  bytes : B → Ssh.Bytes
  num : N → Int
  material : M → SshSpec.Material
  accounts : A → Ssh.Bytes → Option SshSpec.Account

namespace View

variable {B N M A W : Type}

def u32 (x : Std.U32) : UInt32 := UInt32.ofBitVec x.bv
def u8 (x : Std.U8) : UInt8 := UInt8.ofBitVec x.bv

/-- Strict KEX (`SshStrictKex`). -/
def strict : engine.Strict → Ssh.Strict
  | .Off => .off
  | .On => .on

/-- RFC 8308 section 2.4: where the client's EXT_INFO may arrive. -/
def extInfo : engine.ExtInfo → SshSpec.ExtInfo
  | .NotOffered => .notOffered
  | .Offered => .offered
  | .Next => .next
  | .Past => .past

/-! ## Lists held by rings and ordered lists -/

def ringItem {T : Type} (r : ring.Ring T) (k : Nat) : Option T :=
  match r.slots.val[pos r.slots.val.length r.head.val k]? with
  | some (some x) => some x
  | _ => none

/-- The items a ring holds, oldest first. -/
def ringList {T : Type} (r : ring.Ring T) : List T :=
  (List.range r.len.val).filterMap (ringItem r)

def orderedItem {T : Type} (o : ring.Ordered T) (k : Nat) : Option T :=
  match o.slots.val[k]? with
  | some (some x) => some x
  | _ => none

/-- The items an ordered list holds. -/
def orderedList {T : Type} (o : ring.Ordered T) : List T :=
  (List.range o.len.val).filterMap (orderedItem o)

/-- An ordered list `o` holds `xs`. -/
def OrdHolds {T : Type} (o : ring.Ordered T) (xs : List T) : Prop :=
  o.len.val = xs.length ∧ xs.length ≤ o.slots.val.length ∧
    (∀ k (hk : k < xs.length), o.slots.val[k]? = some (some xs[k])) ∧
    ∀ k, xs.length ≤ k → k < o.slots.val.length → o.slots.val[k]? = some none

theorem filterMap_range_eq {T : Type} (f : Nat → Option T) (xs : List T)
    (h : ∀ k (hk : k < xs.length), f k = some xs[k]) :
    (List.range xs.length).filterMap f = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append, ih]
    · have := h ys.length (by simp)
      simp [this]
    · intro k hk
      have := h k (by simp; omega)
      rw [this, List.getElem_append_left hk]

theorem ringList_of_holds {T : Type} {r : ring.Ring T} {xs : List T} (h : Holds r xs) :
    ringList r = xs := by
  unfold ringList
  rw [h.1]
  apply filterMap_range_eq
  intro k hk
  simp [ringItem, h.2.2.2.2 k hk]

theorem orderedList_of_holds {T : Type} {o : ring.Ordered T} {xs : List T} (h : OrdHolds o xs) :
    orderedList o = xs := by
  unfold orderedList
  rw [h.1]
  apply filterMap_range_eq
  intro k hk
  simp [orderedItem, h.2.2.1 k hk]

/-- The item at place `k` of a slab's order. -/
def slabItem {T : Type} (o : ring.Slab T) (k : Nat) : Option T :=
  match o.order.val[k]? with
  | some key =>
    match o.slots.val[key.val]? with
    | some (some x) => some x
    | _ => none
  | none => none

/-- The items a slab holds, in the order they were added. -/
def slabList {T : Type} (o : ring.Slab T) : List T :=
  (List.range o.len.val).filterMap (slabItem o)

/-- A slab `o` holds `xs` at the distinct keys `ks`: place `k` of its order
names key `ks[k]`, whose slot holds `xs[k]`; every other slot is empty; the
order has one place per slot. -/
def SlabHolds {T : Type} (o : ring.Slab T) (ks : List Nat) (xs : List T) : Prop :=
  o.len.val = xs.length ∧ ks.length = xs.length ∧ xs.length ≤ o.slots.val.length ∧
    o.order.val.length = o.slots.val.length ∧ ks.Nodup ∧
    (∀ k (hk : k < xs.length) (hk' : k < ks.length),
      (o.order.val[k]?).map (·.val) = some ks[k] ∧ o.slots.val[ks[k]]? = some (some xs[k])) ∧
    ∀ key, key < o.slots.val.length → key ∉ ks → o.slots.val[key]? = some none

theorem slabList_of_holds {T : Type} {o : ring.Slab T} {ks : List Nat} {xs : List T}
    (h : SlabHolds o ks xs) : slabList o = xs := by
  unfold slabList
  rw [h.1]
  apply filterMap_range_eq
  intro k hk
  obtain ⟨order, slot⟩ := h.2.2.2.2.2.1 k hk (by rw [h.2.1]; exact hk)
  unfold slabItem
  cases ho : o.order.val[k]? with
  | none => rw [ho] at order; simp at order
  | some key =>
    rw [ho] at order
    simp only [Option.map_some, Option.some.injEq] at order
    simp only
    rw [order, slot]

/-- A slab is well formed when it holds the list it is read as, at some keys. -/
def SlabWf {T : Type} (o : ring.Slab T) : Prop := ∃ ks, SlabHolds o ks (slabList o)

theorem slabWf_of_holds {T : Type} {o : ring.Slab T} {ks : List Nat} {xs : List T}
    (h : SlabHolds o ks xs) : SlabWf o := by
  refine ⟨ks, ?_⟩
  rw [slabList_of_holds h]
  exact h

/-- A ring is well formed when it holds the list it is read as. -/
def RingWf {T : Type} (r : ring.Ring T) : Prop := Holds r (ringList r)

def OrdWf {T : Type} (o : ring.Ordered T) : Prop := OrdHolds o (orderedList o)

theorem ringWf_of_holds {T : Type} {r : ring.Ring T} {xs : List T} (h : Holds r xs) : RingWf r := by
  unfold RingWf
  rw [ringList_of_holds h]
  exact h

/-! ## Values -/

section Values

variable (m : Model B N M A)

def ident (v : types.Ident B) : Ssh.Ident :=
  ⟨m.bytes v.proto, m.bytes v.software, v.comments.map m.bytes⟩

def kex (k : types.KexInit B) : Ssh.KexInit where
  cookie := m.bytes k.cookie
  kexAlgs := k.kex.val.map m.bytes
  hostKeyAlgs := k.host_key.val.map m.bytes
  encC2S := k.enc_c2s.val.map m.bytes
  encS2C := k.enc_s2c.val.map m.bytes
  macC2S := k.mac_c2s.val.map m.bytes
  macS2C := k.mac_s2c.val.map m.bytes
  compC2S := k.comp_c2s.val.map m.bytes
  compS2C := k.comp_s2c.val.map m.bytes
  langC2S := k.lang_c2s.val.map m.bytes
  langS2C := k.lang_s2c.val.map m.bytes
  firstKexFollows := k.first_kex_follows
  reserved := u32 k.reserved

def negotiated (n : types.Negotiated B) : Ssh.Negotiated :=
  ⟨m.bytes n.kex, m.bytes n.host_key, m.bytes n.enc_c2s, m.bytes n.enc_s2c, m.bytes n.mac_c2s,
    m.bytes n.mac_s2c, m.bytes n.comp_c2s, m.bytes n.comp_s2c⟩

/-- RFC 4252 sections 7-9: a plan method's name. -/
def method : types.Method → Ssh.Bytes
  | .Publickey => SshSpec.«name» "publickey"
  | .Password => SshSpec.«name» "password"
  | .Hostbased => SshSpec.«name» "hostbased"

def methods (ms : types.Methods) : List Ssh.Bytes :=
  (ms.names.val.take ms.len.val).map method

def authMethod : types.AuthMethod B → Ssh.AuthMethod
  | .None => .methodNone
  | .PublickeyQuery alg blob => .publickeyQuery (m.bytes alg) (m.bytes blob)
  | .PublickeySigned alg key sig => .publickeySigned (m.bytes alg) (m.bytes key) (m.bytes sig)
  | .Password pw => .password (m.bytes pw)
  | .PasswordChange old new => .passwordChange (m.bytes old) (m.bytes new)
  | .Hostbased alg key host user sig =>
      .hostbased (m.bytes alg) (m.bytes key) (m.bytes host) (m.bytes user) (m.bytes sig)
  | .Other label fields => .other (m.bytes label) (m.bytes fields)

def globalReq : types.GlobalReq B → Ssh.GlobalReq
  | .TcpipForward addr port => .tcpipForward (m.bytes addr) (u32 port)
  | .CancelTcpipForward addr port => .cancelTcpipForward (m.bytes addr) (u32 port)
  | .Other label data => .other (m.bytes label) (m.bytes data)

def chanType : types.ChanType B → Ssh.ChanType
  | .Session => .session
  | .X11 addr port => .x11 (m.bytes addr) (u32 port)
  | .ForwardedTcpip a p oa op => .forwardedTcpip (m.bytes a) (u32 p) (m.bytes oa) (u32 op)
  | .DirectTcpip h p oa op => .directTcpip (m.bytes h) (u32 p) (m.bytes oa) (u32 op)
  | .Other label data => .other (m.bytes label) (m.bytes data)

def chanReq : types.ChanReq B → Ssh.ChanReq
  | .PtyReq term cols rows w h modes =>
      .ptyReq (m.bytes term) (u32 cols) (u32 rows) (u32 w) (u32 h) (m.bytes modes)
  | .X11Req single proto cookie screen => .x11Req single (m.bytes proto) (m.bytes cookie) (u32 screen)
  | .Env label value => .env (m.bytes label) (m.bytes value)
  | .Shell => .shell
  | .Exec command => .exec (m.bytes command)
  | .Subsystem label => .subsystem (m.bytes label)
  | .WindowChange cols rows w h => .windowChange (u32 cols) (u32 rows) (u32 w) (u32 h)
  | .XonXoff canDo => .xonXoff canDo
  | .Signal label => .signal (m.bytes label)
  | .ExitStatus status => .exitStatus (u32 status)
  | .ExitSignal label core text lang => .exitSignal (m.bytes label) core (m.bytes text) (m.bytes lang)
  | .Other label data => .other (m.bytes label) (m.bytes data)

def msg : types.Msg B N → Ssh.Msg
  | .Disconnect reason desc lang => .disconnect (u32 reason) (m.bytes desc) (m.bytes lang)
  | .Ignore data => .ignore (m.bytes data)
  | .Unimplemented seq => .unimplemented (u32 seq)
  | .Debug always text lang => .debug always (m.bytes text) (m.bytes lang)
  | .ServiceRequest label => .serviceRequest (m.bytes label)
  | .ServiceAccept label => .serviceAccept (m.bytes label)
  | .Kexinit k => .kexinit (kex m k)
  | .Newkeys => .newkeys
  | .KexdhInit e => .kexdhInit (m.num e)
  | .KexdhReply host f sig => .kexdhReply (m.bytes host) (m.num f) (m.bytes sig)
  | .UserauthRequest r => .userauthRequest (m.bytes r.user) (m.bytes r.service) (authMethod m r.method)
  | .UserauthFailure names partial_success => .userauthFailure (names.val.map m.bytes) partial_success
  | .UserauthFailureMethods ms partial_success => .userauthFailure (methods ms) partial_success
  | .UserauthSuccess => .userauthSuccess
  | .UserauthBanner text lang => .userauthBanner (m.bytes text) (m.bytes lang)
  | .UserauthPkOk alg blob => .userauthPkOk (m.bytes alg) (m.bytes blob)
  | .UserauthPasswdChangereq prompt lang => .userauthPasswdChangereq (m.bytes prompt) (m.bytes lang)
  | .GlobalRequest reply request => .globalRequest reply (globalReq m request)
  | .RequestSuccess data => .requestSuccess (m.bytes data)
  | .RequestFailure => .requestFailure
  | .ChannelOpen sender window maxPacket kind =>
      .channelOpen (u32 sender) (u32 window) (u32 maxPacket) (chanType m kind)
  | .ChannelOpenConfirmation recipient sender window maxPacket data =>
      .channelOpenConfirmation (u32 recipient) (u32 sender) (u32 window) (u32 maxPacket)
        (m.bytes data)
  | .ChannelOpenFailure recipient reason desc lang =>
      .channelOpenFailure (u32 recipient) (u32 reason) (m.bytes desc) (m.bytes lang)
  | .ChannelWindowAdjust recipient bytes => .channelWindowAdjust (u32 recipient) (u32 bytes)
  | .ChannelData recipient data => .channelData (u32 recipient) (m.bytes data)
  | .ChannelExtendedData recipient code data =>
      .channelExtendedData (u32 recipient) (u32 code) (m.bytes data)
  | .ChannelEof recipient => .channelEof (u32 recipient)
  | .ChannelClose recipient => .channelClose (u32 recipient)
  | .ChannelRequest recipient reply request =>
      .channelRequest (u32 recipient) reply (chanReq m request)
  | .ChannelSuccess recipient => .channelSuccess (u32 recipient)
  | .ChannelFailure recipient => .channelFailure (u32 recipient)
  | .Unrecognized number body => .unrecognized (u8 number) (m.bytes body)

def packet (p : types.Packet B N M) : SshSpec.Packet :=
  ⟨msg m p.message, u32 p.sequence, p.epoch.val, p.material.map m.material⟩

def output : types.TransportOutput B N M → SshSpec.TransportOutput
  | .Identification v => .identification (ident m v)
  | .Preamble text => .preamble (m.bytes text)
  | .Packet p => .packet (packet m p)
  | .Close => .close

def dimension : types.Dimension → Ssh.TerminalDimension
  | .Characters v => .characters (u32 v)
  | .Pixels v => .pixels (u32 v)

/-- RFC 4254 section 8: a terminal mode, its opcode and argument. -/
def mode (x : types.TerminalMode) : UInt8 × UInt32 := (u8 x.opcode, u32 x.argument)

/-- A notice. Terminal modes are the ones the engine holds, field by field
(the world read them and left the unknown ones out, `Laws.terminalModes`).
The DEBUG text is the one the engine holds, which the world filtered for
display (`Laws.filterDisplay`). -/
def notice : types.Notice B → SshSpec.Notice
  | .Authenticated user service => .authenticated (m.bytes user) (m.bytes service)
  | .ServiceStarted service => .serviceStarted (m.bytes service)
  | .ServiceMessage service payload =>
      .serviceMessage ((service.map m.bytes).getD []) (m.bytes payload)
  | .X11Cookie session proto fake real =>
      .x11Cookie (u32 session) (m.bytes proto) (m.bytes fake) (m.bytes real)
  | .Global request => .global (globalReq m request)
  | .OpenRequested id kind => .openRequested (u32 id) (chanType m kind)
  | .Opened id => .opened (u32 id)
  | .OpenFailed id reason => .openFailed (u32 id) (u32 reason)
  | .Request id request => .request (u32 id) (chanReq m request)
  | .RequestResult id request accepted => .requestResult (u32 id) (chanReq m request) accepted
  | .GlobalResult request accepted data => .globalResult (globalReq m request) accepted (m.bytes data)
  | .Data id code bytes => .data (u32 id) (code.map u32) (m.bytes bytes)
  | .Eof id => .eof (u32 id)
  | .Closed id => .closed (u32 id)
  | .Terminal id width height modes =>
      .terminal (u32 id) (width.map dimension) (height.map dimension) (modes.val.map mode)
  | .Display text => .display (m.bytes text)
  | .Disconnected reason => .disconnected (u32 reason)

/-- RFC 8308 section 2.4: the place a received message came in. -/
def place : engine.Place → SshSpec.Place
  | .ExtInfo => .extInfo
  | .Other => .other

def inbound (p : engine.Inbound B N) : SshSpec.Inbound :=
  ⟨⟨msg m p.message, m.bytes p.payload⟩, u32 p.sequence, p.service_allowed, place p.place⟩

def exchange (x : engine.Exchange B N M) : SshSpec.Exchange where
  own := kex m x.own
  ownSent := x.own_sent
  peer := x.peer.map (kex m)
  peerPayload := m.bytes x.peer_payload
  negotiated := x.negotiated.map (negotiated m)
  skipNext := x.skip_next
  material := x.material.map m.material
  replySent := x.reply_sent
  pendingDh := x.pending_dh.map m.num
  sentNewkeys := x.sent_newkeys
  receivedNewkeys := x.received_newkeys

def authentication (a : engine.Authentication B) : SshSpec.Authentication where
  user := m.bytes a.user
  service := m.bytes a.service
  completed := a.completed.val.map method
  busy := a.busy
  continuation := a.continuation
  accepted := a.accepted
  failures := a.failures.val

def segment (g : engine.Segment B) : Option UInt32 × Ssh.Bytes :=
  (g.code.map u32, m.bytes g.bytes)

def channel (ch : engine.Channel B) : SshSpec.Channel where
  localId := u32 ch.id
  peer := u32 ch.peer
  kind := chanType m ch.kind
  localSession := ch.local_session
  confirmed := ch.confirmed
  sendWindow := ch.send_window.val
  receiveWindow := ch.receive_window.val
  peerMax := u32 ch.peer_max
  ownMax := u32 ch.own_max
  sentEof := ch.sent_eof
  receivedEof := ch.received_eof
  sentClose := ch.sent_close
  receivedClose := ch.received_close
  closing := ch.closing
  eofDelivered := ch.eof_delivered
  buffered := (ringList ch.buffered).map (segment m)
  started := ch.started
  x11 := ch.x11
  x11Used := ch.x11_used
  exitReported := ch.exit_reported
  localFlow := ch.local_flow

def opening (o : engine.Opening B) : SshSpec.Opening :=
  ⟨u32 o.id, o.peer.map u32, u32 o.window, u32 o.max_packet, chanType m o.kind, o.sent⟩

def forward (f : world.Forward B) : SshSpec.Forward := ⟨m.bytes f.address, u32 f.port⟩

def pendingGlobal (q : engine.PendingGlobal B) : SshSpec.PendingGlobal :=
  ⟨q.want_reply, globalReq m q.request⟩

def pendingRequest (q : engine.PendingRequest B) : SshSpec.PendingRequest :=
  ⟨q.want_reply, chanReq m q.request⟩

/-- `State.requestsIn` at `id`: the requests of the first channel numbered
`id`, as `SshSpec.channel` finds it. -/
def requestsIn (chs : List (engine.Channel B)) (id : UInt32) : List SshSpec.PendingRequest :=
  match chs.find? (fun ch => u32 ch.id == id) with
  | some ch => (ringList ch.requests_in).map (pendingRequest m)
  | none => []

def requestsOut (chs : List (engine.Channel B)) (id : UInt32) : List SshSpec.PendingRequest :=
  match chs.find? (fun ch => u32 ch.id == id) with
  | some ch => (ringList ch.requests_out).map (pendingRequest m)
  | none => []

end Values

/-- The spec state a translated state stands for. It does not depend on the
configuration; the parameter keeps one shape for every relation. -/
def view (m : Model B N M A) (_c : SshSpec.Config) (s : engine.Ssh B W A N M) : SshSpec.State where
  closed := s.closed
  identificationSent := s.identification_sent
  peerIdentification := s.peer_identification.map (ident m)
  exchange := s.exchange.map (exchange m)
  sessionId := s.session_id.map m.bytes
  receiveMaterial := s.receive_material.map m.material
  sendMaterial := s.send_material.map m.material
  receiveEpoch := s.receive_epoch.val
  sendEpoch := s.send_epoch.val
  receiveSequence := u32 s.receive_sequence
  sendSequence := u32 s.send_sequence
  randomIndex := s.random_index.val
  now := s.now.val
  keySince := s.key_since.val
  transmitted := s.transmitted.val
  sentUnderKeys := s.sent_under_keys.val
  receiveKeysAt := u32 s.receive_keys_at
  strict := strict s.strict
  extInfo := extInfo s.ext_info
  unaccounted := s.unaccounted.map (·.val)
  service := s.service.map m.bytes
  auth := authentication m s.auth
  accounts := m.accounts s.accounts
  channels := (slabList s.channels).map (channel m)
  openings := (slabList s.openings).map (opening m)
  localForwards := (orderedList s.local_forwards).map (forward m)
  remoteForwards := (orderedList s.remote_forwards).map (forward m)
  globalIn := (ringList s.global_in).map (pendingGlobal m)
  globalOut := (ringList s.global_out).map (pendingGlobal m)
  requestsIn := requestsIn m (slabList s.channels)
  requestsOut := requestsOut m (slabList s.channels)
  inbox := (ringList s.inbox).map (inbound m)
  transportReady := (ringList s.transport_ready).map (msg m)
  ready := (ringList s.ready).map (msg m)
  output := (ringList s.output).map (output m)
  notices := (ringList s.notices).map (notice m)

/-- The queues' storage, fixed when the engine is built: for each, the
spec's bound in every reachable state (`SshSpec.Memory`). A push into one
of these queues succeeds exactly when the spec state keeps that bound. -/
structure Caps (s : engine.Ssh B W A N M) : Prop where
  output : s.output.slots.val.length = s.settings.output_limit.val + 2
  notices : s.notices.slots.val.length = s.settings.notice_limit.val + 2
  transportReady : s.transport_ready.slots.val.length = s.settings.transport_limit.val + 3
  ready : s.ready.slots.val.length = s.settings.ready_limit.val
  inbox : s.inbox.slots.val.length = s.settings.inbox_limit.val
  globalIn : s.global_in.slots.val.length = s.settings.global_limit.val
  globalOut : s.global_out.slots.val.length = s.settings.global_limit.val

/-- A step that keeps the settings and every queue's storage size keeps
`Caps`. -/
theorem Caps.keep {s s' : engine.Ssh B W A N M} (c : Caps s) (settings : s'.settings = s.settings)
    (output : s'.output.slots.val.length = s.output.slots.val.length)
    (notices : s'.notices.slots.val.length = s.notices.slots.val.length)
    (transportReady : s'.transport_ready.slots.val.length = s.transport_ready.slots.val.length)
    (ready : s'.ready.slots.val.length = s.ready.slots.val.length)
    (inbox : s'.inbox.slots.val.length = s.inbox.slots.val.length)
    (globalIn : s'.global_in.slots.val.length = s.global_in.slots.val.length)
    (globalOut : s'.global_out.slots.val.length = s.global_out.slots.val.length) : Caps s' :=
  ⟨by rw [output, settings, c.output], by rw [notices, settings, c.notices],
    by rw [transportReady, settings, c.transportReady], by rw [ready, settings, c.ready],
    by rw [inbox, settings, c.inbox], by rw [globalIn, settings, c.globalIn],
    by rw [globalOut, settings, c.globalOut]⟩

/-- A retired channel's storage, ready for the next channel: each ring holds
nothing, and the segment and request rings have their setup sizes. -/
def SpareReady (st : engine.Settings) (x : engine.Spare B) : Prop :=
  RingWf x.buffered ∧ RingWf x.requests_in ∧ RingWf x.requests_out ∧
    ringList x.buffered = [] ∧ ringList x.requests_in = [] ∧ ringList x.requests_out = [] ∧
    x.buffered.slots.val.length = st.buffer_limit.val ∧
    x.requests_in.slots.val.length = st.request_limit.val

/-- Every ring, slab and ordered list of the state, the channels' own
included, holds the list it is read as, in storage of its setup size. The
channel and open slabs have one slot per channel number below
`channelLimit`, and each item sits at its own number. -/
structure Wf (s : engine.Ssh B W A N M) : Prop where
  output : RingWf s.output
  ready : RingWf s.ready
  transportReady : RingWf s.transport_ready
  inbox : RingWf s.inbox
  notices : RingWf s.notices
  globalIn : RingWf s.global_in
  globalOut : RingWf s.global_out
  channels : SlabWf s.channels
  openings : SlabWf s.openings
  channelSlots : s.channels.slots.val.length = s.settings.channel_limit.val
  openingSlots : s.openings.slots.val.length = s.settings.channel_limit.val
  channelKeys : ∀ key (ch : engine.Channel B), s.channels.slots.val[key]? = some (some ch) → ch.id.val = key
  openingKeys : ∀ key (o : engine.Opening B), s.openings.slots.val[key]? = some (some o) → o.id.val = key
  localForwards : OrdWf s.local_forwards
  remoteForwards : OrdWf s.remote_forwards
  channelRings : ∀ ch ∈ slabList s.channels,
    RingWf ch.buffered ∧ RingWf ch.requests_in ∧ RingWf ch.requests_out ∧
      ch.buffered.slots.val.length = s.settings.buffer_limit.val ∧
      ch.requests_in.slots.val.length = s.settings.request_limit.val
  caps : Caps s
  spare : RingWf s.spare
  spareSlots : s.spare.slots.val.length = s.settings.channel_limit.val
  spares : ∀ x ∈ ringList s.spare, SpareReady s.settings x
  /-- RFC 4254 section 5.1: a channel and a pending open never hold the same
  local number, so the slot an open leaves is free for its channel. -/
  disjoint : ∀ ch ∈ slabList s.channels, ∀ o ∈ slabList s.openings, ch.id ≠ o.id

/-- Writing a channel with the same number over place `k` keeps the
channels' numbers apart from the opens'. -/
theorem disjoint_set {chs : List (engine.Channel B)} {os : List (engine.Opening B)}
    (d : ∀ ch ∈ chs, ∀ o ∈ os, ch.id ≠ o.id) {k : Nat} (hk : k < chs.length)
    {ch' : engine.Channel B} (same : ch'.id = chs[k].id) :
    ∀ ch ∈ chs.set k ch', ∀ o ∈ os, ch.id ≠ o.id := by
  intro ch mem o mo
  rcases List.mem_or_eq_of_mem_set mem with old | rfl
  · exact d ch old o mo
  · rw [same]; exact d _ (List.getElem_mem hk) o mo

/-- The engine's numeric settings are the configuration's numbers. -/
structure Agrees (st : engine.Settings) (c : SshSpec.Config) : Prop where
  authTimeout : c.authTimeout = st.auth_timeout.val
  maxFailures : c.maxFailures = st.max_failures.val
  receiveWindow : c.receiveWindow = u32 st.receive_window
  receiveMaxPacket : c.receiveMaxPacket = u32 st.receive_max_packet
  inboxLimit : c.inboxLimit = st.inbox_limit.val
  noticeLimit : c.noticeLimit = st.notice_limit.val
  transportLimit : c.transportLimit = st.transport_limit.val
  outputLimit : c.outputLimit = st.output_limit.val
  readyLimit : c.readyLimit = st.ready_limit.val
  globalLimit : c.globalLimit = st.global_limit.val
  requestLimit : c.requestLimit = st.request_limit.val
  channelLimit : c.channelLimit = st.channel_limit.val
  bufferLimit : c.bufferLimit = st.buffer_limit.val

/-- Machine bounds on the trusted settings: every table limit is at most
`engine.LIMIT_MAX` (2^20), so each table the constructor allocates, one
slot per entry, can be laid out in memory (`Settings::addressable`). The
spec's `Config.Valid` states the same bound (`Config.TableBounds`), so every
valid configuration meets it (`limits_of_valid`). The
entries the spec reserves past a limit (two for terminal failure, three
for an exchange) then stay far below the largest `usize`. -/
structure Limits (st : engine.Settings) : Prop where
  inbox : st.inbox_limit.val ≤ 1048576
  notices : st.notice_limit.val ≤ 1048576
  transport : st.transport_limit.val ≤ 1048576
  output : st.output_limit.val ≤ 1048576
  ready : st.ready_limit.val ≤ 1048576
  global : st.global_limit.val ≤ 1048576
  request : st.request_limit.val ≤ 1048576
  channel : st.channel_limit.val ≤ 1048576
  buffer : st.buffer_limit.val ≤ 1048576

end View

open View

/-- The translated state `s` stands for the spec state `a`, a state the
spec reaches from its start. Reachability carries every bound the spec
proves of its reachable states (`SshSpec.Memory`). -/
structure Rel {B N M A W : Type} (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) : Prop where
  wf : Wf s
  agrees : Agrees s.settings c
  limits : Limits s.settings
  reach : SshSpec.Capacity.Steps c (SshSpec.initial c) a
  view : view m c s = a

end SshRefines
