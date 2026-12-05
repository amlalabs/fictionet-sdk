import DnsEngine.Inv.Responder.Run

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
open DnsResponderRun

namespace DnsResponderLift

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- The spec's transport of a translated one, on TCP connection `conn`. -/
def tOf (on : responder.Transport) (conn : Nat) : Dns.Transport :=
  match on with
  | .Udp => .udp
  | .Tcp => .tcp conn

/-- What one `Server::answer` of the query octets `q` on the transport `on`
shows, for the responder `p`: a query handed back as `Missing` is not
served; a dropped query is served with no reply; a reply of `len` octets
at the front of `out'`, sent between any endpoints the transport allows
(`UdpReplyAddressing` over UDP; back between the same endpoints over TCP),
is `ServedOk`. -/
def AnswerServes (p : Dns.Run.Responder) (on : Dns.Transport) (q : Dns.Bytes)
    (o : responder.Outcome) (out' : Slice U8) : Prop :=
  match o with
  | .Missing _ => True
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
  unfold responder.Server.new at run
  by_cases hudp : config.udp_payload < 512#u16
  · simp [hudp] at run
  simp only [hudp, ↓reduceIte] at run
  obtain ⟨octets, readOctets, run⟩ := bind_eq_ok run
  obtain ⟨sections, readSections, run⟩ := bind_eq_ok run
  split at run
  · simp at run
  rename_i sectionsFit
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at sectionsFit
  obtain ⟨sectionLow, sectionHigh⟩ := sectionsFit
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨stage, readStage, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · simp at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  simp only [Result.ok.injEq, Option.some.injEq] at run
  subst s
  exact {
    config_eq := rfl, arenas_eq := rfl, zones_len := rfl, records_len := rfl,
    blocked_len := rfl, octets_len := rfl, data_empty := by simp [dataOf, zoneRows, recordRows],
    udp_payload_ge := by scalar_tac,
    octets_ref := ⟨octets, readOctets⟩,
    sections_ref := ⟨sections, readSections, by scalar_tac, by scalar_tac⟩,
    stage_ref := ⟨stage, readStage⟩ }

private theorem copy_loop_prefix (x out : Slice U8) (source len offset i : Usize) (after : Slice U8)
    (run : responder.names.copy_loop x source len out offset i = ok after) :
    after.length = out.length ∧ after.val.take offset.val = out.val.take offset.val := by
  rw [responder.names.copy_loop] at run
  split at run
  · rename_i more
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨byte, _, run⟩ := bind_eq_ok run
    obtain ⟨target, address, run⟩ := bind_eq_ok run
    obtain ⟨updated, write, run⟩ := bind_eq_ok run
    obtain ⟨next, inc, run⟩ := bind_eq_ok run
    have targetRead := UScalar.add_equiv offset i
    rw [address] at targetRead
    have afterStart : offset.val ≤ target.val := by rw [targetRead.2.1]; omega
    have nextRead := UScalar.add_equiv i 1#usize
    rw [inc] at nextRead
    have nextIndex : next.val = i.val + 1 := nextRead.2.1
    obtain ⟨sameLength, samePrefix⟩ := copy_loop_prefix x updated source len offset next after run
    unfold Slice.update at write
    split at write
    · have success : (ok updated : Result (Slice U8)) ⦃ fun _ => True ⦄ := by simp
      rw [← write] at success
      simp at success
    · rw [Result.ok.injEq] at write
      subst updated
      exact ⟨sameLength.trans (by simp [Slice.length, Slice.from_val]),
        samePrefix.trans (by simp only [Slice.from_val, List.take_set_of_le afterStart])⟩
  · rw [Result.ok.injEq] at run
    subst after
    exact ⟨rfl, rfl⟩
termination_by len.val - i.val
decreasing_by
  have bound : i.val < len.val := by scalar_tac
  omega

/-- A range copy preserves all octets strictly before its destination and
leaves the arena length unchanged, including when it refuses the range. -/
theorem copy_prefix (x out : Slice U8) (source len offset : Usize) (copied : Bool) (after : Slice U8)
    (run : responder.names.copy x source len out offset = ok (copied, after)) :
    after.length = out.length ∧ after.val.take offset.val = out.val.take offset.val := by
  have unchanged (r : ok (false, out) = ok (copied, after)) :
      after.length = out.length ∧ after.val.take offset.val = out.val.take offset.val := by
    rw [Result.ok.injEq, Prod.mk.injEq] at r
    rw [← r.2]
    exact ⟨rfl, rfl⟩
  unfold responder.names.copy at run
  dsimp only at run
  split at run
  · exact unchanged run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · exact unchanged run
  split at run
  · exact unchanged run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  split at run
  · exact unchanged run
  obtain ⟨stored, write, run⟩ := bind_eq_ok run
  rw [Result.ok.injEq, Prod.mk.injEq] at run
  rw [← run.2]
  exact copy_loop_prefix x out source len offset 0#usize stored write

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
  unfold responder.store.Server.append at run
  obtain ⟨⟨octets, write⟩, _, run⟩ := bind_eq_ok run
  change (do
    let (copied, out) ← responder.names.copy bytes 0#usize (Slice.len bytes) octets before.octets_len
    if copied then do
      let end_ ← before.octets_len + Slice.len bytes
      ok (.Ok before.octets_len, {before with octets_len := end_, arenas.octets := write out})
    else ok (.Err .NoRoom, {before with arenas.octets := write out})) = ok (outcome, after) at run
  obtain ⟨⟨copied, out⟩, _, run⟩ := bind_eq_ok run
  cases copied
  · change ok (.Err .NoRoom, { before with arenas.octets := write out }) = ok (outcome, after) at run
    rw [Result.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨_, _, rfl, ⟨rfl, rfl⟩⟩
  · simp only [↓reduceIte] at run
    obtain ⟨end_, advance, run⟩ := bind_eq_ok run
    simp only [Result.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨_, _, rfl, ⟨rfl, advance⟩⟩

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
  obtain ⟨_, ⟨w, hw, hww⟩, hout, _hr4⟩ := hf; obtain ⟨hout', hq⟩ := _hr4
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
        exact absurd (hnone.mp hrs).2 (fun h => h w hw hww)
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
@[simp] abbrev loopSrv (r : Usize × Usize × Option Usize × responder.Server M Z R B O S X × Slice U8 × Slice U8) :
    responder.Server M Z R B O S X := match r with | (_, _, _, srv, _, _) => srv
@[simp] abbrev loopOut (r : Usize × Usize × Option Usize × responder.Server M Z R B O S X × Slice U8 × Slice U8) :
    Slice U8 := match r with | (_, _, _, _, out, _) => out
@[simp] abbrev loopBuf (r : Usize × Usize × Option Usize × responder.Server M Z R B O S X × Slice U8 × Slice U8) :
    Slice U8 := match r with | (_, _, _, _, _, buf) => buf

/-- What the list of served queries produced by `serve_loop` satisfies. -/
structure LoopServed (MI : responder.Memory M Z R B O S X)
    (config : responder.Config) (addresses : Slice Address) (conn : Nat)
    (conns : Nat → Endpoint × Endpoint) (s : responder.Server M Z R B O S X)
    (stream : Slice U8) (i i1 : Nat)
    (r : Usize × Usize × Option Usize × responder.Server M Z R B O S X × Slice U8 × Slice U8)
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
    (r : Usize × Usize × Option Usize × responder.Server M Z R B O S X × Slice U8 × Slice U8) :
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

/-- The loop of `serve`, from any point where it has taken whole frames. -/
theorem serve_loop_ok {MI : responder.Memory M Z R B O S X}
    (A : AnswerContracts MI) (hlaw : DnsResponderArena.MemoryLawful MI)
    (config : responder.Config) (addresses : Slice Address) (conn : Nat)
    (conns : Nat → Endpoint × Endpoint) (stream : Slice U8) (ask : responder.Ask)
    (hstream : stream.length + 65600 ≤ Usize.max) :
    ∀ fuel (s : responder.Server M Z R B O S X) (out buffer : Slice U8) (i i1 turn : Usize) r,
      stream.length + 1 - turn.val ≤ fuel →
      A.Good config s → 65535 ≤ buffer.length → buffer.length + 65600 ≤ Usize.max →
      out.length + 65600 ≤ Usize.max →
      i.val ≤ stream.length → i1.val ≤ out.length → turn.val ≤ i.val →
      responder.stream.serve_loop MI s stream out buffer ask i i1 turn = ok r →
      LoopOk MI A.Good config addresses conn conns s stream out buffer i.val i1.val r := by
  intro fuel
  induction fuel with
  | zero =>
    intro s out buffer i i1 turn r hfuel hg hb hb' ho' hi hi1 ht h
    have hgt : ¬ turn ≤ Slice.len stream := by
      simp only [UScalar.le_equiv, Slice.len_val]; omega
    rw [responder.stream.serve_loop.eq_1] at h
    simp only [hgt, ↓reduceIte, ok.injEq] at h
    subst h
    refine {
      good := hg, data_eq := rfl, read_ge := le_refl _, read_le := hi,
      written_ge := le_refl _, written_le := hi1, out_len := rfl, out_prefix := rfl,
      buf_len := rfl, served := ⟨[], {
        queries := by simp [Dns.Liveness.deframe_neg, wireOf]
        rest_empty := by simp [Dns.Liveness.deframe_neg, wireOf]
        meta_eq := by simp
        replies := by simp [wireOf]
        served_ok := by simp
      }⟩ }
  | succ fuel ih =>
    intro s out buffer i i1 turn r hfuel hg hb hb' ho' hi hi1 ht h
    have empty : ∀ (s1 : responder.Server M Z R B O S X) (buf1 : Slice U8) (mo : Option Usize),
        A.Good config s1 → dataOf MI s1 = dataOf MI s → buf1.length = buffer.length →
        LoopOk MI A.Good config addresses conn conns s stream out buffer i.val i1.val
          (i, i1, mo, s1, out, buf1) := by
      intro s1 buf1 mo hg1 hd1 hl1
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
    rw [responder.stream.serve_loop.eq_1] at h
    by_cases hle : turn ≤ Slice.len stream
    swap
    · simp only [hle, ↓reduceIte, ok.injEq] at h
      subst h
      exact empty s buffer none hg rfl rfl
    simp only [hle, ↓reduceIte] at h
    obtain ⟨rest, hrest, hspec⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec (α := U8)
        { start := i } stream hi)
    try simp only at hspec
    simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst] at h
    obtain ⟨rest1, hrest1, h⟩ := bind_eq_ok h
    rw [hrest, ok.injEq] at hrest1
    subst hrest1
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨o', hparse, hread, hdef⟩ := DnsFraming.parse_deframe rest
    rw [hparse, ok.injEq] at ho
    subst ho
    cases o' with
    | none =>
      simp only [ok.injEq] at h
      subst h
      exact empty s buffer none hg rfl rfl
    | some p =>
      obtain ⟨sm, rest'⟩ := p
      simp only at h
      have hrf : Dns.readFrame (wireOf rest.val) = some (wireOf sm.message.val, wireOf rest'.val) := by
        unfold wireOf; exact hread.symm
      have hrest_eq : rest.val = stream.val.drop i.val := hspec.1
      have hsl : stream.length = stream.val.length := rfl
      have hbl : buffer.length = buffer.val.length := rfl
      have hil : i.val ≤ stream.val.length := hi
      obtain ⟨hroom, hdrop, -⟩ := deframe_take_frame _ _ _ hrf 0
      rw [wireOf_length, wireOf_length] at hroom
      have hrl : rest.val.length = stream.val.length - i.val := by
        rw [hrest_eq]; simp
      have hmsl : sm.message.length = sm.message.val.length := rfl
      have hml : sm.message.length + 2 ≤ Usize.max := by omega
      obtain ⟨taken, htaken, htv⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := Slice.len sm.message) (y := 2#usize) (by scalar_tac))
      obtain ⟨tk, htk, h⟩ := bind_eq_ok h
      rw [htaken, ok.injEq] at htk
      subst htk
      have htkv : taken.val = sm.message.val.length + 2 := by
        rw [htv]; simp [Slice.length]
      obtain ⟨⟨o1, s1, buf1⟩, hans, h⟩ := bind_eq_ok h
      have hql : sm.message.length + 65600 ≤ Usize.max := by omega
      obtain ⟨hg1, hd1, hbl1, hserve⟩ := A.answer hlaw config s .Tcp sm.message buffer ask o1 s1
        buf1 hg hb hb' hql hans
      have hs := hserve addresses conn
      have hnext : i.val + taken.val ≤ stream.length := by omega
      -- the frame taken and what follows it
      have hdef' : ∀ k, Dns.deframe (wireOf ((stream.val.drop i.val).take (taken.val + k))) =
          (wireOf sm.message.val ::
              (Dns.deframe (wireOf ((stream.val.drop (i.val + taken.val)).take k))).1,
            (Dns.deframe (wireOf ((stream.val.drop (i.val + taken.val)).take k))).2) := by
        intro k
        obtain ⟨-, hd2, hdk⟩ := deframe_take_frame _ _ _ hrf k
        rw [wireOf_length] at hd2 hdk
        have e1 : wireOf ((stream.val.drop i.val).take (taken.val + k)) =
            (wireOf rest.val).take (2 + sm.message.val.length + k) := by
          rw [← hrest_eq, wireOf_take, htkv]
          congr 1; omega
        have e2 : wireOf ((stream.val.drop (i.val + taken.val)).take k) =
            (wireOf rest'.val).take k := by
          rw [show stream.val.drop (i.val + taken.val) =
              (stream.val.drop i.val).drop (2 + sm.message.val.length) by
                rw [List.drop_drop]; congr 1; omega,
            ← hrest_eq, ← hd2, wireOf_take, wireOf_drop]
        rw [e1, e2, hdk]
      cases o1 with
      | Missing len =>
        simp at h
        subst h
        exact empty s1 buf1 (some len) hg1 hd1 hbl1
      | Dropped =>
        obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := i) (y := taken) (by scalar_tac))
        obtain ⟨x4, hx4, h⟩ := bind_eq_ok h
        rw [hi4, ok.injEq] at hx4
        subst hx4
        obtain ⟨t1, ht1, ht1v⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := turn) (y := 1#usize) (by scalar_tac))
        replace ht1v : t1.val = turn.val + 1 := by rw [ht1v]; rfl
        obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
        rw [ht1, ok.injEq] at hy1
        subst hy1
        have hrec := ih s1 out buf1 i4 i1 t1 r (by simp only [ht1v]; omega) hg1 (by omega)
          (by omega) ho' (by omega) hi1 (by simp only [ht1v, hi4v]; omega) h
        obtain ⟨ss, hss⟩ := hrec.served
        refine {
          good := hrec.good
          data_eq := hrec.data_eq.trans hd1
          read_ge := by have := hrec.read_ge; omega
          read_le := hrec.read_le
          written_ge := hrec.written_ge
          written_le := hrec.written_le
          out_len := hrec.out_len
          out_prefix := hrec.out_prefix
          buf_len := by rw [hrec.buf_len, hbl1]
          served := ⟨Dns.Run.Served.mk (.tcp conn) (epOf (conns conn).2) (epOf (conns conn).1)
            (wireOf sm.message.val) none false :: ss, {
            queries := by
              have := hdef' (r.1.val - i4.val)
              have hir := hrec.read_ge
              rw [show taken.val + (r.1.val - i4.val) = r.1.val - i.val by omega,
                show i.val + taken.val = i4.val by omega] at this
              rw [this, List.map_cons, hss.queries]
            rest_empty := by
              have := hdef' (r.1.val - i4.val)
              have hir := hrec.read_ge
              rw [show taken.val + (r.1.val - i4.val) = r.1.val - i.val by omega,
                show i.val + taken.val = i4.val by omega] at this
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
      | Reply len =>
        obtain ⟨hlen, hrok⟩ := hs
        obtain ⟨sl, hsl, hslv⟩ := Library.ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec (α := U8)
            { «end» := len } buf1 hlen)
        try simp only at hslv
        simp only [Slice.index_SliceIndexRangeToUsizeSliceInst] at h
        obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
        rw [hsl, ok.injEq] at hx0
        subst hx0
        obtain ⟨⟨s1o, back⟩, hmut, hmutv⟩ := Library.ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec (α := U8)
            { start := i1 } out hi1)
        try simp only at hmutv
        simp only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] at h
        obtain ⟨x1, hx1, h⟩ := bind_eq_ok h
        rw [hmut, ok.injEq] at hx1
        subst hx1
        try simp only at h
        obtain ⟨x2, hx2, h⟩ := bind_eq_ok h
        -- the frame of `sl` the code writes
        obtain ⟨msg, hx2', hmsg⟩ : ∃ msg : fictionet_proto_dns.dns_framing.StreamMessage,
            fictionet_proto_dns.dns_framing.StreamMessage.write_to_prefix msg s1o = ok x2 ∧
              msg.message = sl :=
          ⟨_, hx2, rfl⟩
        obtain ⟨wr, s2, hw, _hr3⟩ := DnsFraming.write_tcpFrame msg s1o
        rw [hmsg] at _hr3
        obtain ⟨hwok, hwsz, hwcut⟩ := _hr3
        rw [hw, ok.injEq] at hx2'
        subst hx2'
        try simp only at h
        cases wr with
        | Err e =>
          simp at h
          subst h
          -- `out` is written back unchanged
          have hs2 : s2 = s1o := by
            by_cases hbig : 2 ^ 16 ≤ sl.length
            · exact (hwsz hbig).2
            · by_cases hcut : s1o.length < sl.length + 2
              · exact (hwcut (Nat.lt_of_not_le hbig) hcut).2
              · obtain ⟨n, hn, -⟩ := hwok (Nat.lt_of_not_le hbig) (Nat.le_of_not_lt hcut)
                cases hn
          have hback : back s2 = out := by
            rw [hs2]
            apply Slice.ext
            rw [hmutv.2.2, hmutv.1]
            rw [setSlice_full _ _ _ hi1 (by simp [Slice.length])]
            exact List.take_append_drop _ _
          rw [hback]
          exact empty s1 buf1 none hg1 hd1 hbl1
        | Ok n =>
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
          have hs1ol : s1o.length = out.length - i1.val := by
            rw [hmutv.2.1]
          have hout1 : (back s2).val = out.val.take i1.val ++ s2.val := by
            rw [hmutv.2.2]
            exact setSlice_full _ _ _ hi1 (by simp only [Slice.length] at hs2l hs1ol ⊢; omega)
          have houtl : out.length = out.val.length := rfl
          have hsum : i1.val + n.val ≤ Usize.max := by
            have := hsml.2
            omega
          obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
            (UScalar.add_spec (x := i1) (y := n) (by scalar_tac))
          replace hi4v : i4.val = i1.val + n.val := by simpa using hi4v
          obtain ⟨x4, hx4, h⟩ := bind_eq_ok h
          rw [hi4, ok.injEq] at hx4
          subst hx4
          obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec
            (UScalar.add_spec (x := i) (y := taken) (by scalar_tac))
          replace hi5v : i5.val = i.val + taken.val := by simpa using hi5v
          obtain ⟨x5, hx5, h⟩ := bind_eq_ok h
          rw [hi5, ok.injEq] at hx5
          subst hx5
          obtain ⟨t1, ht1, ht1v⟩ := Library.ok_of_spec
            (UScalar.add_spec (x := turn) (y := 1#usize) (by scalar_tac))
          replace ht1v : t1.val = turn.val + 1 := by rw [ht1v]; rfl
          obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
          rw [ht1, ok.injEq] at hy1
          subst hy1
          try simp only at h
          have hnl : n.val = sl.length + 2 := hnv'
          have hi14 : i1.val ≤ i4.val := by rw [hi4v]; omega
          have hol1 : (back s2).length = out.length := by
            simp only [Slice.length] at hs2l hs1ol ⊢
            rw [hout1, List.length_append, List.length_take]
            omega
          have hfuel1 : stream.length + 1 - t1.val ≤ fuel := by
            rw [ht1v, ← Nat.sub_sub]; exact Nat.sub_le_of_le_add hfuel
          have hrec := ih s1 (back s2) buf1 i5 i4 t1 r hfuel1 hg1 (by omega)
            (by omega) (by rw [hol1]; exact ho') (by omega)
            (by rw [hol1]; simp only [Slice.length] at hs1ol hsml ⊢; omega)
            (by have := ht1v; have := hi5v; omega) h
          obtain ⟨ss, hss⟩ := hrec.served
          have hsl' : sl.val = buf1.val.take len.val := hslv.1
          refine {
            good := hrec.good
            data_eq := hrec.data_eq.trans hd1
            read_ge := by have := hrec.read_ge; omega
            read_le := hrec.read_le
            written_ge := by have := hrec.written_ge; omega
            written_le := by have hi1r' := hrec.written_le; rw [hol1] at hi1r'; exact hi1r'
            out_len := by rw [hrec.out_len, hol1]
            out_prefix := by
              have h1 : (loopOut r).val.take i1.val = (((loopOut r).val.take i4.val).take i1.val) := by
                rw [List.take_take, Nat.min_eq_left hi14]
              have hlen1 : i1.val ≤ (out.val.take i1.val).length := by
                rw [List.length_take]; exact Nat.le_min.mpr ⟨le_refl _, hi1⟩
              rw [h1, hrec.out_prefix, List.take_take, Nat.min_eq_left hi14, hout1,
                List.take_append_of_le_length hlen1, List.take_take, Nat.min_self]
            buf_len := by rw [hrec.buf_len, hbl1]
            served := ⟨Dns.Run.Served.mk (.tcp conn) (epOf (conns conn).2) (epOf (conns conn).1)
              (wireOf sm.message.val)
              (some (epOf (conns conn).1, epOf (conns conn).2, wireOf sl.val)) false :: ss, {
              queries := by
                have := hdef' (r.1.val - i5.val)
                have hir := hrec.read_ge
                rw [show taken.val + (r.1.val - i5.val) = r.1.val - i.val by omega,
                  show i.val + taken.val = i5.val by omega] at this
                rw [this, List.map_cons, hss.queries]
              rest_empty := by
                have := hdef' (r.1.val - i5.val)
                have hir := hrec.read_ge
                rw [show taken.val + (r.1.val - i5.val) = r.1.val - i.val by omega,
                  show i.val + taken.val = i5.val by omega] at this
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
                -- the frame at `i1`, then what the rest of the loop wrote
                have hpre : (loopOut r).val.take i4.val = (back s2).val.take i4.val := hrec.out_prefix
                have hi1r := hrec.written_ge
                have hsplit : ((loopOut r).val.drop i1.val).take (r.2.1.val - i1.val) =
                    ((loopOut r).val.drop i1.val).take n.val ++
                      ((loopOut r).val.drop i4.val).take (r.2.1.val - i4.val) := by
                  have e1 : r.2.1.val - i1.val = n.val + (r.2.1.val - i4.val) := by
                    rw [hi4v] at hi1r ⊢; omega
                  rw [e1, List.take_add, List.drop_drop]
                  rw [show i1.val + n.val = i4.val from hi4v.symm]
                have hfront : ((loopOut r).val.drop i1.val).take n.val = s2.val.take n.val := by
                  have : ((loopOut r).val.drop i1.val).take n.val =
                      (((loopOut r).val.take i4.val).drop i1.val) := by
                    rw [List.drop_take]; congr 1; clear * - hi4v; omega
                  have hlen1 : i1.val ≤ (out.val.take i1.val).length := by
                    rw [List.length_take]; exact Nat.le_min.mpr ⟨le_refl _, hi1⟩
                  have hi1' : i1.val ≤ out.val.length := hi1
                  rw [this, hpre, hout1, List.take_append, List.take_take, Nat.min_eq_right hi14,
                    List.drop_append_of_le_length hlen1, List.drop_eq_nil_of_le (by simp),
                    List.nil_append, List.length_take, Nat.min_eq_left hi1',
                    show i4.val - i1.val = n.val by rw [hi4v]; exact Nat.add_sub_cancel_left _ _]
                rw [hsplit, wireOf_append, hfront, hntake']
              served_ok := by
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · rw [hsl']
                  exact hrok _ _ _ _ (fun hu => by cases hu) (fun c hc => by cases hc; exact ⟨rfl, rfl⟩)
                · rw [← hd1]; exact hss.served_ok x hx
            }⟩ }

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
    unfold responder.stream.serve at hc
    obtain ⟨r, hr, hc⟩ := bind_eq_ok hc
    have hlo :=
      serve_loop_ok A hlaw config addresses k conns stm ask hst (stm.length + 1) s out buf
        0#usize 0#usize 0#usize r (by simp) hg hb hb' hout' (by simp) (by simp) (le_refl _) hr
    obtain ⟨ss, hss⟩ := hlo.served
    have hg' := hlo.good
    have hd := hlo.data_eq
    have hq := hss.queries
    have hrest := hss.rest_empty
    have hall := hss.meta_eq
    have hrep := hss.replies
    have hok := hss.served_ok
    rcases r with ⟨i, i1, o, ⟨s1, out1, buf1⟩⟩
    simp only [loopSrv, loopOut] at hg' hd hq hrest hrep
    simp at hc
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hc
    refine ⟨hg', hd, ss, ⟨⟨?_, ?_, hall, ?_⟩, hok⟩⟩
    · simpa using hq
    · simpa using hrest
    · simpa using hrep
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
