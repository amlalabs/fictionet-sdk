import TcpLayer.Top.Join.RecordPair

/-! # Where the far end of a connection comes from

"Fill in local socket identifier, remote socket ... some parts of the remote socket may be unspecified in a passive OPEN
and are to be filled in by the parameters of the incoming SYN segment" (RFC 9293 3.10.1). So the remote socket of a
connection is the one that an active OPEN on its record names, or a segment from there came for the connection and its
source is specified (`FarEndNamed`). A connection log that TIME-WAIT reopened keeps the pair of the log before it. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- An active OPEN of the record names the remote socket of `pair`. -/
def Dialled (record : List (Tagged Message)) (pair : Lookup.Pair Address) : Prop :=
  ∃ x ∈ record, ∃ port t here b route, x.opens = some (.active port pair.remoteSocket) ∧
    x.ev = .entry (.user t (.openActive here b route))

/-- An active OPEN of the record names the remote socket of `pair`, or a segment with a specified source came from there. -/
def FarEndNamed (record : List (Tagged Message)) (pair : Lookup.Pair Address) : Prop :=
  Dialled record pair ∨ ∃ x ∈ record, ∃ r m, x.pair = some pair ∧ x.ev = .entry (.received r m) ∧ r.arrival.sourceUnspecified =
      false

/-- An active OPEN names the remote socket of the connection log that it is an own event of. -/
theorem dialled_of_own (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (inside : nm ∈ names log) {c : Inc Message} (member : c ∈ cs nm) {t : Nat} {here : Option Address} {b : Bool}
    {route : Option (List Nat)} (own : .entry (.user t (.openActive here b route)) ∈ c.own) :
    Dialled (subLog nm log) c.pair := by
  obtain ⟨j, own⟩ := List.mem_iff_getElem?.mp own
  obtain ⟨_, y, -, isOpen, onRecord, ⟨-, -, -, opens⟩, -⟩ := place_of_own reads inside member own
  rw [isOpen] at opens
  unfold OpensOk at opens
  split at opens
  · rename_i none_ call; cases call
  · rename_i named call
    exact ⟨y, onRecord, _, _, _, _, _, opens.2 ▸ named, isOpen⟩
  · rename_i call; cases call
  · exact opens.elim

/-- An active OPEN is in the first connection log of its record, and names the remote socket of that log. -/
private theorem far_end_of_active (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (inside : nm ∈ names log) (openFirst : OpenFirst (subLog nm log)) {k : Nat} {c : Inc Message}
    (place : (cs nm)[k]? = some c) {t : Nat} {here : Option Address} {b : Bool} {route : Option (List Nat)}
    (active : Entry.user t (.openActive here b route) ∈ entries c.log) : FarEndNamed (subLog nm log) c.pair := by
  have record := reads.1 nm inside
  have passiveFirst := passiveFirst_of_hostRules reads.2 nm
  have logged := user_entry_mem (rebuilt_call_not_mem record place) active
  obtain ⟨x, first, is⟩ := open_events_first record openFirst passiveFirst k c place _ logged rfl
  cases k with
  | succ k =>
    exact (no_openActive_in_later record openFirst passiveFirst first is.symm
      (activeNoPassiveIcmp_of_hostReads reads inside openFirst _ _ _ _ _ first is.symm) _ c place (Nat.le_add_left 1 k)
      _ _ _ _ active).elim
  | zero =>
    unfold Conn.log at logged
    rw [(first_of_recReads record place).2, List.nil_append] at logged
    exact .inl (dialled_of_own reads inside (List.mem_of_getElem? place) logged)

/-- The far end of a connection log that starts with no segment is named on the record, once it has one or an active
OPEN. -/
private theorem far_end_of_start (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (inside : nm ∈ names log) (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm)) {k : Nat}
    {c : Inc Message} (place : (cs nm)[k]? = some c) (start : c.start = .fresh ∨ c.start = .listen)
    (some_ : ¬ NoSegments c.proto ∨ openedActively (entries c.log) = true) : FarEndNamed (subLog nm log) c.pair := by
  by_contra unnamed
  have passive : ∀ t here b route, Entry.user t (.openActive here b route) ∉ entries c.log := fun _ _ _ _ active =>
    unnamed (far_end_of_active reads inside openFirst place active)
  refine some_.elim (fun some_ => some_ ?_) fun active =>
    let ⟨_, _, _, _, there⟩ := active_mem active
    passive _ _ _ _ there
  have none_ := noSegments_of_unheard reads inside (List.mem_of_getElem? place)
    (by rw [carried_proj_nil (reads.1 nm inside) clean place start]; exact fun _ no => nomatch no) c.own.length
  rw [List.take_length] at none_
  exact none_ passive fun _ x there r m pair is =>
    Bool.of_not_eq_false fun specified => unnamed (.inr ⟨x, there, r, m, pair, is, specified⟩)

/-- The far end of every connection log that has a segment or an active OPEN is named on the record. -/
private theorem far_end_of_log (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (inside : nm ∈ names log) (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm)) :
    ∀ (k : Nat) (c : Inc Message), (cs nm)[k]? = some c →
      ¬ NoSegments c.proto ∨ openedActively (entries c.log) = true → FarEndNamed (subLog nm log) c.pair := by
  have record := reads.1 nm inside
  intro k
  induction k with
  | zero => exact fun c place => far_end_of_start reads inside openFirst clean place (.inl (first_of_recReads record place).1)
  | succ k ih =>
    intro c place some_
    have before := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1)
    obtain ⟨b, ⟨-, next, carried⟩, -⟩ := follows_at none _ k _ c record.2.1 before place
    cases start : c.start with
    | fresh => exact far_end_of_start reads inside openFirst clean place (.inl start) some_
    | listen => exact far_end_of_start reads inside openFirst clean place (.inr start) some_
    | resumed => simp only [start] at carried
    | reopened =>
      rw [start] at next
      obtain ⟨r, last, -⟩ := nextStart_reopened _ b (next.resolve_right nofun).symm
      rw [(pairsLinked_at _ k _ c record.2.2.1 before place).resolve_right (by simp [start])]
      exact ih _ before (.inl fun none_ => none_ _ (List.mem_of_getLast? last) (.inr ⟨r, rfl⟩))

/-- **The far end of a connection that a record holds** is one that an active OPEN names, or that a segment came from. -/
theorem far_end_named (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (inside : nm ∈ names log)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm)) {c : Inc Message} (member : c ∈ cs nm)
    (holds : tcbsOf c ≠ []) : FarEndNamed (subLog nm log) c.pair := by
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  refine far_end_of_log reads inside openFirst clean k c place (or_iff_not_imp_left.mpr fun none_ => ?_)
  have start := phase_of_noSegments (a := c.agreed) (not_not.mp none_)
  unfold tcbsOf at holds
  rw [start] at holds
  change activeOpen c.log = true
  grind

#print axioms far_end_named

end TcpLayerTopJoin
