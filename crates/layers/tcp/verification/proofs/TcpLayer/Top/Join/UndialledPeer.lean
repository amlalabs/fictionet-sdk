import TcpLayer.Top.Join.QueueSent
import TcpLayer.Top.Join.RecordDialled

/-! # A peer that sends only what came from this host gets nothing

No OPEN names the address `peer` (`Undialled`). So a segment for it is no connection's: it is the reset for a segment that has none
itself, or the SYN,ACK of a cookie for a SYN with no ACK (`reply_of_undialled`). When each octet that comes from there stood at its
place in a segment that went there, as with the host itself, no such segment can be the first: nothing goes there
(`nothing_to_undialled`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {peer : Address}

/-- No passive OPEN is on the log, and no active one to `peer`. -/
def Undialled (log : List (HostEv Message)) (peer : Address) : Prop :=
  ∀ nm, ∀ x ∈ subLog nm log, ∀ t, (∀ w, x.ev ≠ .entry (.user t (.openPassive w))) ∧
    ∀ here b route port remote, x.ev = .entry (.user t (.openActive here b route)) → x.opens = some (.active port remote) →
      remote.address ≠ peer

/-- The segment `bytes` answers `heard`, which is no reset: with a reset, or with an ACK where `heard` has none. -/
private def Answers (heard bytes : Bytes) : Prop :=
  (parseHeader heard).flags.rst = false ∧ ((parseHeader bytes).flags.rst = true ∨
    (parseHeader heard).flags.ack = false ∧ (parseHeader bytes).flags.ack = true)

private theorem header_of_encodes {net : Network} {seg : Segment} {bytes : Bytes} (encodes : Encodes net seg bytes) :
    seg.header = parseHeader bytes := by
  obtain ⟨-, -, -, -, -, _, -, rfl⟩ := (Wire.decode_ok_iff net bytes seg).mp encodes.1
  rfl

/-- **A segment for `peer` answers one from there.** -/
private theorem reply_of_undialled (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (undialled : Undialled log peer) {src : Address} {bytes : Bytes}
        (down : (src, peer, bytes) ∈ segmentsOf (log.flatMap HostEv.down)) :
    ∃ dst s, .segment peer dst s ∈ log.flatMap HostEv.below ∧ fixedHeaderLen ≤ s.bytes.length ∧ Answers s.bytes bytes := by
  obtain ⟨item, there, is⟩ := List.mem_filterMap.mp down
  obtain ⟨e, logged, made⟩ := List.mem_flatMap.mp there
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp logged
  have rule := reads.2.1 i _ at_
  have reply {a : Arriving} {r : Segment} {bs : Bytes} {diffserv} (is_ : item = .reply a.destination a.source diffserv bs)
      (below : .segment a.source a.destination a.s ∈ e.below) (accepted : a.Accepted) (encodes : ReplyOk a (some (r, bs)))
      (answers : a.seg.header.flags.rst = false ∧ (r.header.flags.rst = true ∨
        a.seg.header.flags.ack = false ∧ r.header.flags.ack = true)) :
      ∃ dst s, .segment peer dst s ∈ log.flatMap HostEv.below ∧ fixedHeaderLen ≤ s.bytes.length ∧ Answers s.bytes bytes := by
    subst is_
    cases is
    obtain ⟨_, -, long, -, -, -, -, header, -⟩ := accepted
    obtain ⟨_, -, encodes⟩ := encodes
    rw [header, header_of_encodes encodes] at answers
    exact ⟨_, _, List.mem_flatMap_of_mem logged below, long, answers⟩
  cases e with
  | conn nm x =>
    obtain ⟨ends, _, ev⟩ := x
    cases ends <;> [cases made; skip]
    obtain ⟨_, sent, rfl⟩ := List.mem_map.mp made
    cases ev with
    | entry e =>
      cases e <;> obtain _ | ⟨_, ⟨⟩⟩ := sent <;> cases is
      have member := TcpLayerCookie.mem_subLog_of_conn_mem' logged
      obtain ⟨_, same, _, on, _, _, _, _, _, opens, asked⟩ :=
        dialled_of_sent reads (mem_names_of_conn_mem logged) (fun x on t => (undialled _ x on t).1) member rfl
      cases same
      exact absurd rfl ((undialled _ _ on _).2 _ _ _ _ _ asked opens)
    | _ => cases sent
  | closed t a out =>
    obtain ⟨-, accepted, encodes, -, -, answer⟩ := rule
    cases out with
    | none => cases made
    | some out =>
      unfold ClosedOk at answer
      split at answer
      · cases answer
      · rename_i heard
        obtain ⟨_, same, form⟩ := answer
        cases same
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at heard
        exact reply (List.mem_singleton.mp made) (List.mem_singleton_self _) accepted encodes ⟨heard.2, .inl form.2.2.2.1⟩
  | listen t nm a out =>
    obtain ⟨-, accepted, encodes, _, -, -, answer⟩ := rule
    cases out with
    | none => cases made
    | some out =>
      obtain ⟨-, -, heard, -, form⟩ := answer
      exact reply (List.mem_singleton.mp made) (List.mem_singleton_self _) accepted encodes ⟨heard, .inl form.2.2.2.1⟩
  | cookie t a diffserv out =>
    obtain ⟨-, accepted, encodes, -, -, -, -, _, _, -, -, form, -⟩ := rule
    exact reply (List.mem_singleton.mp made) (List.mem_singleton_self _) accepted encodes
      ⟨form.bare_syn.2.2.1, .inr ⟨form.bare_syn.2.1, by rw [form.flags]; rfl⟩⟩
  | _ => cases made

/-- What the host's log takes from below, the log of the calls does. -/
private theorem below_of_host {es : List (CallsEv Message)} {src dst : Address} {s : SegmentIn}
    (came : .segment src dst s ∈ (toHostLog es).flatMap HostEv.below) : .host (.segment src dst s) ∈ es.flatMap CallsEv.below := by
  induction es with
  | nil => cases came
  | cons e es ih =>
    rw [← List.singleton_append, toHostLog_append, List.flatMap_append, List.mem_append] at came
    rw [List.flatMap_cons, List.mem_append]
    refine came.imp (fun new => ?_) ih
    obtain ⟨h, logged, takes⟩ := List.mem_flatMap.mp new
    cases e with
    | host => obtain rfl := List.mem_singleton.mp logged; exact List.mem_map.mpr ⟨_, takes, rfl⟩
    | release _ _ closes | unsentSeg _ _ _ _ _ closes | pathLimited _ _ _ _ _ _ closes =>
      cases closes <;> simp only [toHostLog, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ↓reduceIte,
        Bool.false_eq_true] at logged <;> grind [HostEv.below, Tagged.below, Ev.below]
    | _ => grind [toHostLog, HostEv.below, Tagged.below, Ev.below, CallsEv.below]

/-- Such a segment was handed to IP for `peer`, and IP did not refuse it. -/
def GoesTo (es : List (CallsEv Message)) (peer : Address) (bytes : Bytes) : Prop :=
  ∃ e ∈ es, ¬ IsRefused e ∧ ∃ src, (src, peer, bytes) ∈ segmentsOf e.down

/-- **Nothing goes to a peer that no OPEN names, when all that comes from there had gone there.** -/
theorem nothing_to_undialled {es : List (CallsEv Message)} {owed : OwedState}
    (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig (toHostLog es) cs cookies) (kept : owedState es = some owed)
    (undialled : Undialled (toHostLog es) peer)
    (back : ∀ dst s, .host (.segment peer dst s) ∈ es.flatMap CallsEv.below → ∀ (i : Nat) (b : UInt8), s.bytes[i]? = some b →
      ∃ bytes, GoesTo es peer bytes ∧ bytes[i]? = some b) (bytes : Bytes) : ¬ GoesTo es peer bytes := by
  have heard {bytes} (went : GoesTo es peer bytes) : ∃ heard back : Bytes, GoesTo es peer back ∧ Answers heard bytes ∧
      (parseHeader heard).flags = (parseHeader back).flags := by
    obtain ⟨_, inside, whole, _, down⟩ := went
    obtain ⟨dst, s, came, long, answers⟩ :=
      reply_of_undialled reads undialled ((sent_or_queued whole down kept inside).resolve_right nofun)
    obtain ⟨_, at_⟩ : ∃ b, s.bytes[13]? = some b := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) long)⟩
    obtain ⟨back_, went, same⟩ := back dst s (below_of_host came) 13 _ at_
    exact ⟨_, back_, went, answers, by simp only [parseHeader, byteAt, List.getD_eq_getElem?_getD, at_, same]⟩
  -- What went there is a reset: it answers what went there before it, and that would be an ACK.
  have reset {bytes} (went : GoesTo es peer bytes) : (parseHeader bytes).flags.rst = true := by
    obtain ⟨_, _, before, answers, same⟩ := heard went
    obtain ⟨_, _, -, earlier, -⟩ := heard before
    unfold Answers at answers earlier
    rw [same] at answers
    grind
  intro went
  obtain ⟨_, _, before, answers, same⟩ := heard went
  exact Bool.false_ne_true (answers.1.symm.trans ((congrArg Flags.rst same).trans (reset before)))

#print axioms nothing_to_undialled

end TcpLayerTopJoin
