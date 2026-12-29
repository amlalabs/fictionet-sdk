import DnsEngine.Inv.Responder.Run
import DnsEngine.Effect.Responder.Resolve.AnswerOrFail
import DnsEngine.Effect.Responder.New
import DnsEngine.Effect.Responder.Names.Copy
import DnsEngine.Effect.Responder.Store.Append
import DnsEngine.Effect.Responder.Stream.Serve
import DnsEngine.Lemmas.Responder.Udp
import Library
import DnsFraming

/-! # From one answer to the UDP and TCP calls

`DnsResponderRun.meets_rfc_of` asks for a contract per call. The UDP and
TCP calls both come down to `Server::answer`: a UDP call answers its one
datagram and `udp::udp_reply` addresses the reply; a TCP call
(`stream::serve`) reads whole frames one after another with
`StreamMessage::parse`, answers each, and frames each reply with
`StreamMessage::write_to_prefix`.

* `AnswerServes`: what one answer must show: with any endpoints its reply
  is addressed between as the transport asks, the served query is
  `Dns.Run.ServedOk`.
* `AnswerContracts`: the constructor, the store calls and one answer.
* `udp_of_answer`, `tcp_of_answer`: the UDP and TCP contracts from the
  answer contract, through `DnsResponderUdp.udp_reply_rfc` and
  `DnsFraming.parse_deframe` and `DnsFraming.write_tcpFrame`.
* `meets_rfc_of_answer`: `MeetsRfc` from `AnswerContracts`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsResponderRun

namespace DnsResponderLift


variable {M Z R B O S X : Type}


/-- The spec's transport of a translated one, on TCP connection `conn`. -/
def tOf (on : responder.Transport) (conn : Nat) : Dns.Transport :=
  match on with
  | .Udp => .udp
  | .Tcp => .tcp conn

/-- What one `Server::answer` of the query octets `q` on the transport `on`
shows, for the responder `p`: a query handed back as `Missing` is not
served; `NoRoom` does not happen with the room `AnswerContracts` gives; a dropped query is served with no reply; a reply of `len` octets
at the front of `out'`, sent between any endpoints the transport allows
(`UdpReplyAddressing` over UDP; back between the same endpoints over TCP),
is `ServedOk`. -/
def AnswerServes (p : Dns.Run.Responder) (on : Dns.Transport) (q : Dns.Bytes)
    (o : responder.Outcome) (out' : Slice U8) : Prop :=
  match o with
  | .Missing _ => True
  | .NoRoom _ => False
  | .Dropped => ∀ src dst, Dns.Run.ServedOk p { on := on, src := src, dst := dst, query := q, reply := none, sessionUnavailable := false }
  | .Reply len => len.val ≤ out'.length ∧
      ∀ src dst rs rd, (on = .udp → Dns.UdpReplyAddressing p.permitted p.addresses src dst rs rd) →
        (∀ c, on = .tcp c → rs = dst ∧ rd = src) →
        Dns.Run.ServedOk p {
          on := on,
          src := src,
          dst := dst,
          query := q,
          reply := some (rs, rd, wireOf (out'.val.take len.val)),
          sessionUnavailable := false }

/-- The contracts with the UDP and TCP calls replaced by one answer. -/
structure AnswerContracts (MI : responder.Memory M Z R B O S X) where
  /-- The invariant, for the configuration the server was made with. -/
  Good : responder.Config → responder.Server M Z R B O S X → Prop
  /-- `Server::new` establishes it. -/
  new : DnsResponderArena.MemoryLawful MI → ∀ config arenas s0,
    responder.Server.new MI config arenas = ok (some s0) → Good config s0
  /-- Adding data keeps it. -/
  store : DnsResponderArena.MemoryLawful MI → ∀ config s c a s', Good config s →
    (∀ l r addrs q o k, c ≠ .udp l r addrs q o k) → (∀ k st o b a', c ≠ .tcp k st o b a') →
    Called MI s c a s' → Good config s'
  /-- One answer keeps it, the data and the length of `out`, and serves its
  query as `AnswerServes` asks, on any TCP connection and with any
  interface addresses. -/
  answer : DnsResponderArena.MemoryLawful MI → ∀ config s on query out ask o s' out',
    Good config s → 65535 ≤ out.length → out.length + 65600 ≤ Usize.max →
    query.length + 65600 ≤ Usize.max →
    responder.resolve.Server.answer MI s on query out ask = ok (o, s', out') →
    Good config s' ∧ dataOf MI s' = dataOf MI s ∧ out'.length = out.length ∧
    ∀ addresses conn, AnswerServes ((respOf config addresses).withData (dataOf MI s))
      (tOf on conn) (wireOf query.val) o out'

/-- With room for any reply, `answer_or_fail` is `answer` over TCP. -/
theorem AnswerContracts.answer_or_fail {MI : responder.Memory M Z R B O S X} (A : AnswerContracts MI)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {query out out' : Slice U8} {ask : responder.Ask}
    {o : responder.Outcome} (hg : A.Good config s) (hout : 65535 ≤ out.length)
    (hout' : out.length + 65600 ≤ Usize.max) (hq : query.length + 65600 ≤ Usize.max)
    (run : responder.resolve.Server.answer_or_fail MI s query out ask = ok (o, s', out')) :
    A.Good config s' ∧ dataOf MI s' = dataOf MI s ∧ out'.length = out.length ∧
    ∀ addresses conn, AnswerServes ((respOf config addresses).withData (dataOf MI s))
      (.tcp conn) (wireOf query.val) o out' := by
  cases (DnsEffect.Responder.Resolve.answer_or_fail_effect MI s query out ask _).mp run with
  | answered answer _ => exact A.answer hlaw config s .Tcp query out ask o s' out' hg hout hout' hq answer
  | failed answer _ _ =>
    exact ((A.answer hlaw config s .Tcp query out ask _ _ _ hg hout hout' hq answer).2.2.2
      (Slice.new _) 0).elim

/-- A successfully constructed responder owns the supplied arenas, with
zero live rows and no served data. It keeps the arena views checked by
the constructor for subsequent writes. -/
structure NewEmpty (MI : responder.Memory M Z R B O S X)
    (config : responder.Config) (arenas : responder.Arenas M Z R B O S X)
    (s : responder.Server M Z R B O S X) : Prop where
  config_eq : s.config = config
  arenas_eq : s.arenas = arenas
  zones_len : s.zones_len = 0#usize
  records_len : s.records_len = 0#usize
  blocked_len : s.blocked_len = 0#usize
  octets_len : s.octets_len = 0#usize
  data_empty : dataOf MI s = ⟨[], []⟩
  udp_payload_ge : 512 ≤ config.udp_payload.val
  octets_ref : ∃ octets, MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref arenas.octets = ok octets
  sections_ref : ∃ sections, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref arenas.sections = ok sections ∧
    2 ≤ sections.length ∧ sections.length ≤ 65536
  stage_ref : ∃ stage, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref arenas.stage = ok stage

theorem new_empty (MI : responder.Memory M Z R B O S X)
    (config : responder.Config) (arenas : responder.Arenas M Z R B O S X)
    (s : responder.Server M Z R B O S X)
    (run : responder.Server.new MI config arenas = ok (some s)) :
    NewEmpty MI config arenas s := by
  match (DnsEffect.Responder.new_effect MI config arenas _).mp run with
  | .made (big := big) (sized := sized) (viewStage := viewStage) (fields := fields) .. =>
    match sized with
    | .sized (viewOctets := viewOctets) (viewSections := viewSections) (least := least) (most := most) .. =>
      have hdata : dataOf MI s = ⟨[], []⟩ := by
        simp [dataOf, zoneRows, recordRows, fields.zones_len, fields.records_len]
      exact {
        config_eq := fields.config, arenas_eq := fields.arenas, zones_len := fields.zones_len,
        records_len := fields.records_len, blocked_len := fields.blocked_len,
        octets_len := fields.octets_len, data_empty := hdata,
        udp_payload_ge := by scalar_tac,
        octets_ref := ⟨_, viewOctets⟩,
        sections_ref := ⟨_, viewSections, least, most⟩,
        stage_ref := ⟨_, viewStage⟩ }

/-- A range copy preserves all octets strictly before its destination and
leaves the arena length unchanged, including when it refuses the range. -/
theorem copy_prefix (x out : Slice U8) (source len offset : Usize) (copied : Bool) (after : Slice U8)
    (run : responder.names.copy x source len out offset = ok (copied, after)) :
    after.length = out.length ∧ after.val.take offset.val = out.val.take offset.val := by
  cases (DnsEffect.Responder.Names.copy_effect _ _ _ _ _ _ _).mp run with
  | refused _ => exact ⟨rfl, rfl⟩
  | copied fitsX fitsOut written =>
    have hx : source.val + len.val ≤ x.val.length := fitsX
    have ho : offset.val + len.val ≤ out.val.length := fitsOut
    have hl := DnsEffect.Responder.Names.copied_length x.val out.val source.val offset.val len.val
      hx ho
    have hle : offset.val ≤ out.val.length := by omega
    refine ⟨by simp only [Slice.length]; rw [written, hl], ?_⟩
    rw [written]
    simp only [DnsEffect.Responder.Names.copied]
    rw [List.take_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]

/-- Appending octets preserves all record arenas and counts. Successful
appends return the former end and move it by the number of copied octets. -/
theorem append_frame (MI : responder.Memory M Z R B O S X)
    (before after : responder.Server M Z R B O S X) (bytes : Slice U8)
    (outcome : core.result.Result Usize responder.Refusal)
    (run : responder.store.Server.append MI before bytes = ok (outcome, after)) :
    ∃ storage count,
      after = { before with octets_len := count, arenas.octets := storage } ∧
      match outcome with
      | .Ok at_ => at_ = before.octets_len ∧ at_ + Slice.len bytes = ok count
      | .Err refusal => refusal = .NoRoom ∧ count = before.octets_len := by
  cases (DnsEffect.Responder.Store.append_effect MI before bytes outcome after).mp run with
  | copied _ _ count =>
    refine ⟨_, _, rfl, ?_⟩
    exact ⟨rfl, count⟩
  | noRoom _ _ =>
    refine ⟨_, _, rfl, ?_⟩
    exact ⟨rfl, rfl⟩

/-! ## UDP -/

theorem udp_of_answer {MI : responder.Memory M Z R B O S X}
    (A : AnswerContracts MI) (hlaw : DnsResponderArena.MemoryLawful MI)
    (config : responder.Config) (addresses : Slice Address) (s : responder.Server M Z R B O S X)
    (l r : Endpoint) (q out : Slice U8) (ask : responder.Ask) (a : Returned)
    (s' : responder.Server M Z R B O S X) (conns : Nat → Endpoint × Endpoint)
    (hg : A.Good config s) (hf : CallFits addresses (.udp l r addresses q out ask))
    (hc : Called MI s (.udp l r addresses q out ask) a s') :
    A.Good config s' ∧ dataOf MI s' = dataOf MI s ∧
    ∃ ss, CallServes conns (.udp l r addresses q out ask) a ss ∧
      ∀ x ∈ ss, Dns.Run.ServedOk ((respOf config addresses).withData (dataOf MI s)) x := by
  obtain ⟨_, hout, _hr4⟩ := hf; obtain ⟨hout', hq⟩ := _hr4
  cases a with
  | udp o out' rep =>
    obtain ⟨hans, hrep⟩ := hc
    obtain ⟨hg', hd, -, hserve⟩ := A.answer hlaw config s .Udp q out ask o s' out' hg hout hout' hq hans
    refine ⟨hg', hd, ?_⟩
    have hs := hserve addresses 0
    obtain ⟨res, hres, haddr, hnone⟩ := DnsResponderUdp.udp_reply_rfc l r addresses
    rw [hres, ok.injEq] at hrep
    subst hrep
    cases o with
    | Missing len => exact ⟨[], rfl, by simp⟩
    | NoRoom len => exact hs.elim
    | Dropped =>
      refine ⟨_, rfl, ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hs _ _
    | Reply len =>
      refine ⟨_, rfl, ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      cases hrs : res with
      | none =>
        have hnotdir : ¬ Dns.Run.DirectedToResponder ((respOf config addresses).withData (dataOf MI s))
            { on := .udp, src := epOf r, dst := epOf l, query := wireOf q.val, reply := none,
              sessionUnavailable := false } := by
          intro hdir
          obtain ⟨hown, hng⟩ := hdir.2 rfl
          rcases hnone.mp hrs with hno | hgrp
          · exact hno hown
          · exact Bool.false_ne_true (hng.symm.trans hgrp)
        exact ⟨fun hd => absurd hd hnotdir, fun hd => absurd hd hnotdir,
          fun hd => absurd hd hnotdir, fun _ _ _ h => by cases h⟩
      | some u =>
        exact hs.2 (epOf r) (epOf l) (epOf u.local) (epOf u.remote)
          (fun _ => haddr u hrs) (fun c hc => by cases hc)
  | tcp _ _ _ | zone _ | added _ => exact absurd hc (by simp [Called])

/-! ## TCP -/

/-- `setSlice!` of a list as long as the rest is the front and that list. -/
theorem setSlice_full {α : Type} (s s' : List α) (i : Nat) (hi : i ≤ s.length)
    (hl : s'.length = s.length - i) : s.setSlice! i s' = s.take i ++ s' := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (le_of_eq hl), List.take_of_length_le (le_refl _),
    List.drop_eq_nil_of_le (by omega), List.append_nil]

/-- The whole frames `Dns.deframe` reads off the front of a stream that
`Dns.readFrame` splits. -/
theorem deframe_take_frame (s : Dns.Bytes) (m rest : Dns.Bytes)
    (h : Dns.readFrame s = some (m, rest)) (k : Nat) :
    2 + m.length ≤ s.length ∧ s.drop (2 + m.length) = rest ∧
      Dns.deframe (s.take (2 + m.length + k)) =
        (m :: (Dns.deframe (rest.take k)).1, (Dns.deframe (rest.take k)).2) := by
  unfold Dns.readFrame at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlen : (Dns.slice s 2 (Dns.be16 s 0)).length = Dns.be16 s 0 := by
      simp only [Dns.slice, List.length_take, List.length_drop]; omega
    rw [hlen]
    refine ⟨by omega, rfl, ?_⟩
    have hb : Dns.be16 (s.take (2 + Dns.be16 s 0 + k)) 0 = Dns.be16 s 0 := by
      simp only [Dns.be16, Dns.slice, List.drop_zero, List.take_take]
      congr 2; omega
    have hc' : 2 ≤ (s.take (2 + Dns.be16 s 0 + k)).length ∧
        2 + Dns.be16 (s.take (2 + Dns.be16 s 0 + k)) 0 ≤ (s.take (2 + Dns.be16 s 0 + k)).length := by
      rw [hb, List.length_take]; omega
    rw [Dns.Liveness.deframe_pos hc', hb]
    have hsl : Dns.slice (s.take (2 + Dns.be16 s 0 + k)) 2 (Dns.be16 s 0) =
        Dns.slice s 2 (Dns.be16 s 0) := by
      simp only [Dns.slice, List.drop_take]
      rw [List.take_take]; congr 1; omega
    have hdr : (s.take (2 + Dns.be16 s 0 + k)).drop (2 + Dns.be16 s 0) =
        (s.drop (2 + Dns.be16 s 0)).take k := by
      rw [List.drop_take]; congr 1; omega
    rw [hsl, hdr]
  · cases h

/-- Projections out of `serve_loop`'s result tuple. -/
@[simp] abbrev loopSrv (r : Usize × Usize × responder.stream.Stop × responder.Server M Z R B O S X × Slice U8 × Slice U8) :
    responder.Server M Z R B O S X := match r with | (_, _, _, srv, _, _) => srv
@[simp] abbrev loopOut (r : Usize × Usize × responder.stream.Stop × responder.Server M Z R B O S X × Slice U8 × Slice U8) :
    Slice U8 := match r with | (_, _, _, _, out, _) => out
@[simp] abbrev loopBuf (r : Usize × Usize × responder.stream.Stop × responder.Server M Z R B O S X × Slice U8 × Slice U8) :
    Slice U8 := match r with | (_, _, _, _, _, buf) => buf

/-- What the list of served queries produced by `serve_loop` satisfies. -/
structure LoopServed (MI : responder.Memory M Z R B O S X)
    (config : responder.Config) (addresses : Slice Address) (conn : Nat)
    (conns : Nat → Endpoint × Endpoint) (s : responder.Server M Z R B O S X)
    (stream : Slice U8) (i i1 : Nat)
    (r : Usize × Usize × responder.stream.Stop × responder.Server M Z R B O S X × Slice U8 × Slice U8)
    (ss : List Dns.Run.Served) : Prop where
  queries : ss.map Dns.Run.Served.query =
    (Dns.deframe (wireOf ((stream.val.drop i).take (r.1.val - i)))).1
  rest_empty : (Dns.deframe (wireOf ((stream.val.drop i).take (r.1.val - i)))).2 = []
  meta_eq : ∀ x ∈ ss, x.on = .tcp conn ∧ x.src = epOf (conns conn).2 ∧ x.dst = epOf (conns conn).1 ∧
    x.sessionUnavailable = false
  replies : (ss.filterMap (fun x => x.reply.map (fun r => Dns.tcpFrame r.2.2))).flatten =
    wireOf (((loopOut r).val.drop i1).take (r.2.1.val - i1))
  served_ok : ∀ x ∈ ss, Dns.Run.ServedOk ((respOf config addresses).withData (dataOf MI s)) x

/-- What a run of `serve`'s loop from `i`, `i1` shows. -/
structure LoopOk (MI : responder.Memory M Z R B O S X)
    (Good : responder.Config → responder.Server M Z R B O S X → Prop)
    (config : responder.Config) (addresses : Slice Address) (conn : Nat)
    (conns : Nat → Endpoint × Endpoint) (s : responder.Server M Z R B O S X)
    (stream out buffer : Slice U8) (i i1 : Nat)
    (r : Usize × Usize × responder.stream.Stop × responder.Server M Z R B O S X × Slice U8 × Slice U8) :
    Prop where
  good : Good config (loopSrv r)
  data_eq : dataOf MI (loopSrv r) = dataOf MI s
  read_ge : i ≤ r.1.val
  read_le : r.1.val ≤ stream.length
  written_ge : i1 ≤ r.2.1.val
  written_le : r.2.1.val ≤ out.length
  out_len : (loopOut r).length = out.length
  out_prefix : (loopOut r).val.take i1 = out.val.take i1
  buf_len : (loopBuf r).length = buffer.length
  served : ∃ ss : List Dns.Run.Served, LoopServed MI config addresses conn conns s stream i i1 r ss

theorem wireOf_append (a b : List U8) : wireOf (a ++ b) = wireOf a ++ wireOf b := by
  simp [wireOf]

theorem wireOf_take (a : List U8) (n : Nat) : wireOf (a.take n) = (wireOf a).take n := by
  simp [wireOf, List.map_take]

theorem wireOf_drop (a : List U8) (n : Nat) : wireOf (a.drop n) = (wireOf a).drop n := by
  simp [wireOf, List.map_drop]

theorem wireOf_length (a : List U8) : (wireOf a).length = a.length := by
  simp [wireOf]

/-- A walk of `serve`'s loop that stops where it is, having taken no frame. -/
theorem loop_empty {MI : responder.Memory M Z R B O S X}
    {Good : responder.Config → responder.Server M Z R B O S X → Prop}
    {config : responder.Config} {addresses : Slice Address} {conn : Nat}
    {conns : Nat → Endpoint × Endpoint} {s : responder.Server M Z R B O S X}
    {stream out buffer : Slice U8} {i i1 : Usize}
    (s1 : responder.Server M Z R B O S X) (buf1 : Slice U8) (stop : responder.stream.Stop)
    (hg1 : Good config s1) (hd1 : dataOf MI s1 = dataOf MI s) (hl1 : buf1.length = buffer.length)
    (hi : i.val ≤ stream.length) (hi1 : i1.val ≤ out.length) :
    LoopOk MI Good config addresses conn conns s stream out buffer i.val i1.val
      (i, i1, stop, s1, out, buf1) := by
  refine {
    good := hg1, data_eq := hd1, read_ge := le_refl _, read_le := hi,
    written_ge := le_refl _, written_le := hi1, out_len := rfl, out_prefix := rfl,
    buf_len := hl1, served := ⟨[], {
      queries := by simp [Dns.Liveness.deframe_neg, wireOf]
      rest_empty := by simp [Dns.Liveness.deframe_neg, wireOf]
      meta_eq := by simp
      replies := by simp [wireOf]
      served_ok := by simp
    }⟩ }

/-- The frame `Framed` takes at `i`: `taken` octets, its message first in
what the spec deframes from `i` on. -/
theorem framed_deframe {stream : Slice U8} {i : Usize}
    {sm : fictionet_proto_dns.dns_framing.StreamMessage} {taken : Usize}
    (framed : DnsEffect.Responder.Stream.Framed stream i sm taken) (hi : i.val ≤ stream.length) :
    taken.val = sm.message.val.length + 2 ∧ i.val + taken.val ≤ stream.length ∧
      ∀ k, Dns.deframe (wireOf ((stream.val.drop i.val).take (taken.val + k))) =
        (wireOf sm.message.val ::
            (Dns.deframe (wireOf ((stream.val.drop (i.val + taken.val)).take k))).1,
          (Dns.deframe (wireOf ((stream.val.drop (i.val + taken.val)).take k))).2) := by
  cases framed with
  | @parse rest tail _ _ slice parsed size =>
  obtain ⟨rest', hrest, hspec⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec (α := U8)
      { start := i } stream hi)
  try simp only at hspec
  simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst] at slice
  rw [hrest, ok.injEq] at slice
  subst slice
  obtain ⟨o', hparse, hread, -⟩ := DnsFraming.parse_deframe rest'
  rw [parsed, ok.injEq] at hparse
  subst hparse
  have hrf : Dns.readFrame (wireOf rest'.val) = some (wireOf sm.message.val, wireOf tail.val) := by
    unfold wireOf; exact hread.symm
  have hrest_eq : rest'.val = stream.val.drop i.val := hspec.1
  have hsl : stream.length = stream.val.length := rfl
  have hil : i.val ≤ stream.val.length := hi
  obtain ⟨hroom, -, -⟩ := deframe_take_frame _ _ _ hrf 0
  rw [wireOf_length, wireOf_length] at hroom
  have hrl : rest'.val.length = stream.val.length - i.val := by
    rw [hrest_eq]; simp
  have htkv : taken.val = sm.message.val.length + 2 := by rw [size]
  refine ⟨htkv, by omega, fun k => ?_⟩
  obtain ⟨-, hd2, hdk⟩ := deframe_take_frame _ _ _ hrf k
  rw [wireOf_length] at hd2 hdk
  have e1 : wireOf ((stream.val.drop i.val).take (taken.val + k)) =
      (wireOf rest'.val).take (2 + sm.message.val.length + k) := by
    rw [← hrest_eq, wireOf_take, htkv]
    congr 1; omega
  have e2 : wireOf ((stream.val.drop (i.val + taken.val)).take k) =
      (wireOf tail.val).take k := by
    rw [show stream.val.drop (i.val + taken.val) =
        (stream.val.drop i.val).drop (2 + sm.message.val.length) by
          rw [List.drop_drop]; congr 1; omega,
      ← hrest_eq, ← hd2, wireOf_take, wireOf_drop]
  rw [e1, e2, hdk]

/-- The walk of `serve`'s loop, from any point where it has taken whole frames. -/
theorem serves_ok {MI : responder.Memory M Z R B O S X}
    (A : AnswerContracts MI) (hlaw : DnsResponderArena.MemoryLawful MI)
    (config : responder.Config) (addresses : Slice Address) (conn : Nat)
    (conns : Nat → Endpoint × Endpoint) (stream : Slice U8) (ask : responder.Ask)
    (hstream : stream.length + 65600 ≤ Usize.max)
    {st : DnsEffect.Responder.Stream.ServeState M Z R B O S X} {turn : Usize}
    {fin : DnsEffect.Responder.Stream.ServeState M Z R B O S X} {stop : responder.stream.Stop}
    (walk : DnsEffect.Responder.Stream.Serves MI stream ask st turn fin stop) :
    A.Good config st.server → 65535 ≤ st.buffer.length → st.buffer.length + 65600 ≤ Usize.max →
      st.out.length + 65600 ≤ Usize.max →
      st.consumed.val ≤ stream.length → st.written.val ≤ st.out.length →
      turn.val ≤ st.consumed.val →
      LoopOk MI A.Good config addresses conn conns st.server stream st.out st.buffer st.consumed.val
        st.written.val (fin.tuple stop) := by
  induction walk with
  | spent _ =>
    intro hg _ _ _ hi hi1 _
    exact loop_empty _ _ _ hg rfl rfl hi hi1
  | incomplete _ _ _ =>
    intro hg _ _ _ hi hi1 _
    exact loop_empty _ _ _ hg rfl rfl hi hi1
  | @dropped st fin turn turn1 taken consumed1 sm server1 buffer1 stop _ framed answered moved
      next _ ih =>
    intro hg hb hb' ho' hi hi1 ht
    obtain ⟨htkv, hnext, hdef'⟩ := framed_deframe framed hi
    have hql : sm.message.length + 65600 ≤ Usize.max := by
      have : sm.message.length = sm.message.val.length := rfl
      omega
    obtain ⟨hg1, hd1, hbl1, hserve⟩ := A.answer_or_fail hlaw hg hb hb' hql answered
    have hs := hserve addresses conn
    have hrec := ih hg1 (by dsimp only; omega) (by dsimp only; omega) ho' (by dsimp only; omega)
      hi1 (by dsimp only; omega)
    generalize fin.tuple stop = r at hrec ⊢
    obtain ⟨ss, hss⟩ := hrec.served
    refine {
      good := hrec.good
      data_eq := hrec.data_eq.trans hd1
      read_ge := by have := hrec.read_ge; dsimp only at this; omega
      read_le := hrec.read_le
      written_ge := hrec.written_ge
      written_le := hrec.written_le
      out_len := hrec.out_len
      out_prefix := hrec.out_prefix
      buf_len := by rw [hrec.buf_len]; exact hbl1
      served := ⟨Dns.Run.Served.mk (.tcp conn) (epOf (conns conn).2) (epOf (conns conn).1)
        (wireOf sm.message.val) none false :: ss, {
        queries := by
          have := hdef' (r.1.val - consumed1.val)
          have hir := hrec.read_ge
          dsimp only at hir
          rw [show taken.val + (r.1.val - consumed1.val) = r.1.val - st.consumed.val by omega,
            show st.consumed.val + taken.val = consumed1.val by omega] at this
          rw [this, List.map_cons, hss.queries]
        rest_empty := by
          have := hdef' (r.1.val - consumed1.val)
          have hir := hrec.read_ge
          dsimp only at hir
          rw [show taken.val + (r.1.val - consumed1.val) = r.1.val - st.consumed.val by omega,
            show st.consumed.val + taken.val = consumed1.val by omega] at this
          rw [this]; exact hss.rest_empty
        meta_eq := by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · exact hss.meta_eq x hx
        replies := by
          simp only [List.filterMap_cons, Option.map_none]
          exact hss.replies
        served_ok := by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hs _ _
          · rw [← hd1]; exact hss.served_ok x hx
      }⟩ }
  | @replied st fin turn turn1 taken consumed1 written1 len n sm reply server1 buffer1 s1o s2 back
      stop _ framed answered sliced view wrote advanced moved next _ ih =>
    intro hg hb hb' ho' hi hi1 ht
    obtain ⟨htkv, hnext, hdef'⟩ := framed_deframe framed hi
    have hql : sm.message.length + 65600 ≤ Usize.max := by
      have : sm.message.length = sm.message.val.length := rfl
      omega
    obtain ⟨hg1, hd1, hbl1, hserve⟩ := A.answer_or_fail hlaw hg hb hb' hql answered
    obtain ⟨hlen, hrok⟩ := hserve addresses conn
    obtain ⟨sl, hsl, hslv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec (α := U8)
        { «end» := len } buffer1 hlen)
    try simp only at hslv
    simp only [Slice.index_SliceIndexRangeToUsizeSliceInst] at sliced
    rw [hsl, ok.injEq] at sliced
    obtain ⟨⟨s1m, backm⟩, hmut, hmutv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec (α := U8)
        { start := st.written } st.out hi1)
    try simp only at hmutv
    simp only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] at view
    rw [hmut, ok.injEq, Prod.mk.injEq] at view
    have h1 := view.1.symm
    have h2 := view.2.symm
    subst h1 h2
    obtain ⟨wr, s2', hw, _hr3⟩ := DnsFraming.write_tcpFrame reply s1o
    rw [← sliced] at _hr3
    obtain ⟨hwok, hwsz, hwcut⟩ := _hr3
    rw [wrote, ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hsml : sl.length < 2 ^ 16 ∧ sl.length + 2 ≤ s1o.length := by
      by_cases hbig : 2 ^ 16 ≤ sl.length
      · cases (hwsz hbig).1
      · by_cases hcut : s1o.length < sl.length + 2
        · cases (hwcut (Nat.lt_of_not_le hbig) hcut).1
        · exact ⟨Nat.lt_of_not_le hbig, Nat.le_of_not_lt hcut⟩
    obtain ⟨n', hn', hnv, _hr2⟩ := hwok hsml.1 hsml.2; obtain ⟨hntake, hndrop⟩ := _hr2
    cases hn'
    have hfl : (Dns.tcpFrame (wireOf sl.val)).length = sl.val.length + 2 := by
      simp [Dns.tcpFrame, wireOf]; omega
    have hntake' : wireOf (s2.val.take n.val) = Dns.tcpFrame (wireOf sl.val) := hntake
    have hnv' : n.val = sl.val.length + 2 := by rw [← hfl]; exact hnv
    have hsll : sl.length = sl.val.length := rfl
    have hs1oll : s1o.length = s1o.val.length := rfl
    have hs2l : s2.length = s1o.length := by
      have e1 := congrArg List.length hndrop
      have e2 := congrArg List.length hntake'
      simp only [List.length_drop, wireOf_length, List.length_take, hfl] at e1 e2
      simp only [Slice.length]
      have := hsml.2
      omega
    have hs1ol : s1o.length = st.out.length - st.written.val := by
      rw [hmutv.2.1]
    have hout1 : (back s2).val = st.out.val.take st.written.val ++ s2.val := by
      rw [hmutv.2.2]
      exact setSlice_full _ _ _ hi1 (by simp only [Slice.length] at hs2l hs1ol ⊢; omega)
    have houtl : st.out.length = st.out.val.length := rfl
    have hnl : n.val = sl.length + 2 := hnv'
    have hi14 : st.written.val ≤ written1.val := by rw [advanced]; omega
    have hol1 : (back s2).length = st.out.length := by
      simp only [Slice.length] at hs2l hs1ol ⊢
      rw [hout1, List.length_append, List.length_take]
      omega
    have hrec := ih hg1 (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; rw [hol1]; exact ho') (by dsimp only; omega)
      (by dsimp only; rw [hol1]; simp only [Slice.length] at hs1ol hsml ⊢; omega)
      (by dsimp only; omega)
    generalize fin.tuple stop = r at hrec ⊢
    obtain ⟨ss, hss⟩ := hrec.served
    have hsl' : sl.val = buffer1.val.take len.val := hslv.1
    have hi4v := advanced
    refine {
      good := hrec.good
      data_eq := hrec.data_eq.trans hd1
      read_ge := by have := hrec.read_ge; dsimp only at this; omega
      read_le := hrec.read_le
      written_ge := by have := hrec.written_ge; dsimp only at this; omega
      written_le := by have hi1r' := hrec.written_le; dsimp only at hi1r'; rw [hol1] at hi1r'; exact hi1r'
      out_len := by have := hrec.out_len; dsimp only at this; rw [this, hol1]
      out_prefix := by
        have h1 : (loopOut r).val.take st.written.val =
            (((loopOut r).val.take written1.val).take st.written.val) := by
          rw [List.take_take, Nat.min_eq_left hi14]
        have hlen1 : st.written.val ≤ (st.out.val.take st.written.val).length := by
          rw [List.length_take]; exact Nat.le_min.mpr ⟨le_refl _, hi1⟩
        have hpre := hrec.out_prefix
        dsimp only at hpre
        rw [h1, hpre, List.take_take, Nat.min_eq_left hi14, hout1,
          List.take_append_of_le_length hlen1, List.take_take, Nat.min_self]
      buf_len := by rw [hrec.buf_len]; exact hbl1
      served := ⟨Dns.Run.Served.mk (.tcp conn) (epOf (conns conn).2) (epOf (conns conn).1)
        (wireOf sm.message.val)
        (some (epOf (conns conn).1, epOf (conns conn).2, wireOf sl.val)) false :: ss, {
        queries := by
          have := hdef' (r.1.val - consumed1.val)
          have hir := hrec.read_ge
          dsimp only at hir
          rw [show taken.val + (r.1.val - consumed1.val) = r.1.val - st.consumed.val by omega,
            show st.consumed.val + taken.val = consumed1.val by omega] at this
          rw [this, List.map_cons, hss.queries]
        rest_empty := by
          have := hdef' (r.1.val - consumed1.val)
          have hir := hrec.read_ge
          dsimp only at hir
          rw [show taken.val + (r.1.val - consumed1.val) = r.1.val - st.consumed.val by omega,
            show st.consumed.val + taken.val = consumed1.val by omega] at this
          rw [this]; exact hss.rest_empty
        meta_eq := by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · exact hss.meta_eq x hx
        replies := by
          simp only [List.filterMap_cons, Option.map_some, List.flatten_cons]
          rw [hss.replies]
          have hpre : (loopOut r).val.take written1.val = (back s2).val.take written1.val :=
            hrec.out_prefix
          have hi1r := hrec.written_ge
          dsimp only at hi1r
          have hsplit : ((loopOut r).val.drop st.written.val).take (r.2.1.val - st.written.val) =
              ((loopOut r).val.drop st.written.val).take n.val ++
                ((loopOut r).val.drop written1.val).take (r.2.1.val - written1.val) := by
            have e1 : r.2.1.val - st.written.val = n.val + (r.2.1.val - written1.val) := by
              rw [hi4v] at hi1r ⊢; omega
            rw [e1, List.take_add, List.drop_drop]
            rw [show st.written.val + n.val = written1.val from hi4v.symm]
          have hfront : ((loopOut r).val.drop st.written.val).take n.val = s2.val.take n.val := by
            have : ((loopOut r).val.drop st.written.val).take n.val =
                (((loopOut r).val.take written1.val).drop st.written.val) := by
              rw [List.drop_take]; congr 1; clear * - hi4v; omega
            have hlen1 : st.written.val ≤ (st.out.val.take st.written.val).length := by
              rw [List.length_take]; exact Nat.le_min.mpr ⟨le_refl _, hi1⟩
            have hi1' : st.written.val ≤ st.out.val.length := hi1
            rw [this, hpre, hout1, List.take_append, List.take_take, Nat.min_eq_right hi14,
              List.drop_append_of_le_length hlen1, List.drop_eq_nil_of_le (by simp),
              List.nil_append, List.length_take, Nat.min_eq_left hi1',
              show written1.val - st.written.val = n.val by
                rw [hi4v]; exact Nat.add_sub_cancel_left _ _]
          rw [hsplit, wireOf_append, hfront, hntake']
        served_ok := by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · rw [hsl']
            exact hrok _ _ _ _ (fun hu => by cases hu) (fun c hc => by cases hc; exact ⟨rfl, rfl⟩)
          · rw [← hd1]; exact hss.served_ok x hx
      }⟩ }
  | @unwritten st turn taken len needed sm reply server1 buffer1 s1o s2 back flaw _ framed answered sliced
      view wrote _ =>
    intro hg hb hb' ho' hi hi1 _
    obtain ⟨htkv, hnext, -⟩ := framed_deframe framed hi
    have hql : sm.message.length + 65600 ≤ Usize.max := by
      have : sm.message.length = sm.message.val.length := rfl
      omega
    obtain ⟨hg1, hd1, hbl1, hserve⟩ := A.answer_or_fail hlaw hg hb hb' hql answered
    obtain ⟨hlen, -⟩ := hserve addresses conn
    obtain ⟨sl, hsl, -⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec (α := U8)
        { «end» := len } buffer1 hlen)
    simp only [Slice.index_SliceIndexRangeToUsizeSliceInst] at sliced
    rw [hsl, ok.injEq] at sliced
    obtain ⟨⟨s1m, backm⟩, hmut, hmutv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec (α := U8)
        { start := st.written } st.out hi1)
    try simp only at hmutv
    simp only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] at view
    rw [hmut, ok.injEq, Prod.mk.injEq] at view
    have h1 := view.1.symm
    have h2 := view.2.symm
    subst h1 h2
    obtain ⟨wr, s2', hw, _hr3⟩ := DnsFraming.write_tcpFrame reply s1o
    rw [← sliced] at _hr3
    obtain ⟨hwok, hwsz, hwcut⟩ := _hr3
    rw [wrote, ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hs2 : s2 = s1o := by
      by_cases hbig : 2 ^ 16 ≤ sl.length
      · exact (hwsz hbig).2
      · by_cases hcut : s1o.length < sl.length + 2
        · exact (hwcut (Nat.lt_of_not_le hbig) hcut).2
        · obtain ⟨n, hn, -⟩ := hwok (Nat.lt_of_not_le hbig) (Nat.le_of_not_lt hcut)
          cases hn
    have hback : back s2 = st.out := by
      rw [hs2]
      apply Slice.ext
      rw [hmutv.2.2, hmutv.1]
      rw [setSlice_full _ _ _ hi1 (by simp [])]
      exact List.take_append_drop _ _
    show LoopOk MI A.Good config addresses conn conns st.server stream st.out st.buffer
      st.consumed.val st.written.val (st.consumed, st.written, .OutFull needed, server1, back s2, buffer1)
    rw [hback]
    exact loop_empty server1 buffer1 _ hg1 hd1 hbl1 hi hi1
  | @crowded st turn taken len sm server1 buffer1 _ framed answered =>
    intro hg hb hb' _ hi hi1 _
    obtain ⟨htkv, hnext, -⟩ := framed_deframe framed hi
    have hql : sm.message.length + 65600 ≤ Usize.max := by
      have : sm.message.length = sm.message.val.length := rfl
      omega
    exact ((A.answer_or_fail hlaw hg hb hb' hql answered).2.2.2 addresses conn).elim
  | @wanting st turn taken len sm server1 buffer1 _ framed answered =>
    intro hg hb hb' _ hi hi1 _
    obtain ⟨htkv, hnext, -⟩ := framed_deframe framed hi
    have hql : sm.message.length + 65600 ≤ Usize.max := by
      have : sm.message.length = sm.message.val.length := rfl
      omega
    obtain ⟨hg1, hd1, hbl1, -⟩ := A.answer_or_fail hlaw hg hb hb' hql answered
    exact loop_empty server1 buffer1 _ hg1 hd1 hbl1 hi hi1

/-- `serve` on a whole call. -/
theorem tcp_of_answer {MI : responder.Memory M Z R B O S X}
    (A : AnswerContracts MI) (hlaw : DnsResponderArena.MemoryLawful MI)
    (config : responder.Config) (addresses : Slice Address) (s : responder.Server M Z R B O S X)
    (k : Nat) (stm out buf : Slice U8) (ask : responder.Ask) (a : Returned)
    (s' : responder.Server M Z R B O S X) (conns : Nat → Endpoint × Endpoint)
    (hg : A.Good config s) (hf : CallFits addresses (.tcp k stm out buf ask))
    (hc : Called MI s (.tcp k stm out buf ask) a s') :
    A.Good config s' ∧ dataOf MI s' = dataOf MI s ∧
    ∃ ss, CallServes conns (.tcp k stm out buf ask) a ss ∧
      ∀ x ∈ ss, Dns.Run.ServedOk ((respOf config addresses).withData (dataOf MI s)) x := by
  obtain ⟨hout, hout', hb, _hr1⟩ := hf; obtain ⟨hb', hst⟩ := _hr1
  cases a with
  | tcp sv out' buf' =>
    simp only [Called] at hc
    cases (DnsEffect.Responder.Stream.serve_effect MI s stm out buf ask _).mp hc with
    | @run fin stop _ walk consumed written _ =>
    have hlo := serves_ok A hlaw config addresses k conns stm ask hst walk hg hb hb' hout'
      (by simp [DnsEffect.Responder.Stream.start]) (by simp [DnsEffect.Responder.Stream.start])
      (le_refl _)
    obtain ⟨ss, hss⟩ := hlo.served
    have hg' := hlo.good
    have hd := hlo.data_eq
    have hq := hss.queries
    have hrest := hss.rest_empty
    have hall := hss.meta_eq
    have hrep := hss.replies
    have hok := hss.served_ok
    simp only [loopSrv, loopOut, DnsEffect.Responder.Stream.ServeState.tuple,
      DnsEffect.Responder.Stream.start] at hg' hd hq hrest hrep hok
    refine ⟨hg', hd, ss, ?_⟩
    refine ⟨⟨?_, ?_, hall, ?_⟩, hok⟩
    · simpa [consumed] using hq
    · simpa [consumed] using hrest
    · simpa [written] using hrep
  | udp _ _ _ | zone _ | added _ => exact absurd hc (by simp [Called])

/-- The contracts from the answer contract. -/
def contracts_of {MI : responder.Memory M Z R B O S X}
    (A : AnswerContracts MI) : Contracts MI where
  Good := A.Good
  new := A.new
  store := A.store
  udp := fun hlaw config addresses s l r q out ask a s' conns hg hf hc =>
    udp_of_answer A hlaw config addresses s l r q out ask a s' conns hg hf hc
  tcp := fun hlaw config addresses s k st out buf ask a s' conns hg hf hc =>
    tcp_of_answer A hlaw config addresses s k st out buf ask a s' conns hg hf hc

/-- The top statement from the answer contract. -/
theorem meets_rfc_of_answer {MI : responder.Memory M Z R B O S X}
    (A : AnswerContracts MI) : MeetsRfc MI :=
  meets_rfc_of (contracts_of A)

end DnsResponderLift
