import RfcFormTcpR3TimeWaitSyn
import StackProofs.Acceptance.NumberMoves
import StackProofs.Acceptance.OnePairRun.Redial

/-! # A host that dials one pair twice

The two dials of `OnePairRun/Redial.lean` on one host, each on a record of its own. RFC 9293 allows the host's log, and both SYNs are
what `FirstSyn.number_moves` speaks of. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.ZeroWindow TcpProtoSpec.EndpointSatisfiable

set_option autoImplicit false

namespace StackAccept.OnePair

def ends : Lookup.Pair AddressesRoutes.Address := ⟨⟨.v4 0x0a000001#32, 59103⟩, ⟨.v4 0x0a000002#32, 80⟩⟩

/-- An entry as it stands on the host's log; the OPEN names its port and its peer. -/
def tagged (e : Entry Unit) : Tagged Unit :=
  ⟨some ends, match e with | .user _ (.openActive ..) => some (.active 59103 ⟨.v4 0x0a000002#32, 80⟩) | _ => none, .entry e⟩

def redial : List (HostEv Unit) := givenUp.map (.conn 1 <| tagged ·) ++ again.map (.conn 2 <| tagged ·)

def dialOf (log : List (Entry Unit)) : Inc Unit := ⟨⟨.fresh, agreed, [], log.map .entry⟩, ends⟩

def conns : Nat → List (Inc Unit)
  | 1 => [dialOf givenUp]
  | 2 => [dialOf again]
  | _ => []

def hostConfig (secret : Nat) : NamedConfig := .all (config 669149199 secret)

/-- A dial on a record of its own, read by RFC 9293. -/
theorem record_reads {log : List (Entry Unit)} {nm : Nat} {stale : Inc Unit → Nat → List (Option Bool)} {handed : Inc Unit → Bool}
    (ok : EndpointTrace (config 669149199) 0 exNet 0 ecfg agreed log) (sorted : (log.map Entry.time).Pairwise (· ≤ ·))
    (fits : ∀ e ∈ log, TagOk ends (tagged e) ∧ (Ev.entry e).Ok exNet) (next : nextStart (dialOf log).toConn = .fresh)
    (none_came : ∀ x m, .received x m ∉ log) :
    RecReads (ownConfig hostConfig nm) 0 0 ecfg (log.map tagged) [dialOf log] stale handed := by
  have own : entries (dialOf log).log = log := R3Witnesses.entries_map_entry log
  refine recReads_replace_handedOff (h₁ := fun _ => false) (fun _ _ _ => rfl) ((recReads_iff_of_all_none ?_).mpr
    ⟨⟨_, [], rfl, rfl, rfl⟩, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩)
  · intro c has i x m came
    obtain rfl := List.mem_singleton.mp has
    exact (none_came x m (List.mem_of_getElem? (own ▸ came))).elim
  · intro c has _
    obtain rfl : dialOf log = c := by simpa using has
    exact .inl next
  · simp [dialOf, tagged]
  · rw [List.map_map, List.pairwise_map]
    refine (List.pairwise_map.mp sorted).imp fun le ta tb isA isB => ?_
    cases isA; cases isB; exact le
  · intro k x at_
    obtain ⟨e, here, rfl⟩ := List.getElem?_map .. ▸ at_ |> Option.map_eq_some_iff.mp
    exact ⟨dialOf log, by simp [incAt, dialOf, (List.getElem?_eq_some_iff.mp here).1], (fits e (List.mem_of_getElem? here)).1⟩
  · intro c has
    obtain rfl := List.mem_singleton.mp has
    refine ⟨exNet, rfl, ?_, ?_⟩
    · rintro _ there
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp there
      exact (fits e inside).2
    · rw [own, show (dialOf log).own.any Ev.isRebuilt = false by simp [dialOf, Ev.isRebuilt]]
      exact ((endpointTrace_iff_untimed_and_ackDeadlines ..).mp ok).1

/-- Every entry of the two dials fits their pair. -/
theorem fits : ∀ log ∈ [givenUp, again], ∀ e ∈ log, TagOk ends (tagged e) ∧ (Ev.entry e).Ok exNet := by
  simp only [givenUp, again, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals try trivial
  all_goals intro lp rp la is; simp only [tagged, Ev.ends, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at is
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := is
    exact ⟨by decide +kernel, by decide +kernel, rfl⟩

/-- The first dial has the connection until it is given up, and then the second. -/
theorem holder {i nm : Nat} {p : Lookup.Pair AddressesRoutes.Address} (has : p ∈ (recordAt conns (redial.take i) nm).tcbs) :
    nm = if i < 5 then 1 else 2 := by
  have table : ∀ i < 9, (i < 5 → (recordAt conns (redial.take i) 2).tcbs = []) ∧
    (5 ≤ i → (recordAt conns (redial.take i) 1).tcbs = []) := by decide +kernel
  have same : redial.take i = redial.take (min i 8) := by rw [List.take_eq_take_iff]; simp [redial, givenUp, again]
  obtain ⟨early, late⟩ := table (min i 8) (by omega)
  rw [← same] at early late
  match nm with
  | 1 =>
    split <;> [rfl; skip]
    rw [late (by omega)] at has; cases has
  | 2 =>
    split <;> [skip; rfl]
    rw [early (by omega)] at has; cases has
  | 0 | n + 3 => cases has

/-- What stands at each place of the host's log. -/
theorem of_redial {i : Nat} {ev : HostEv Unit} (at_ : redial[i]? = some ev) :
    (i < 5 ∧ ∃ e ∈ givenUp, ev = .conn 1 (tagged e)) ∨ (5 ≤ i ∧ ∃ e ∈ again, ev = .conn 2 (tagged e)) := by
  by_cases early : i < 5
  · rw [redial, List.getElem?_append_left early, List.getElem?_map] at at_
    obtain ⟨e, here, rfl⟩ := Option.map_eq_some_iff.mp at_
    exact .inl ⟨early, e, List.mem_of_getElem? here, rfl⟩
  · rw [redial, List.getElem?_append_right (Nat.le_of_not_lt early), List.getElem?_map] at at_
    obtain ⟨e, here, rfl⟩ := Option.map_eq_some_iff.mp at_
    exact .inr ⟨Nat.le_of_not_lt early, e, List.mem_of_getElem? here, rfl⟩

/-- **The rules of RFC 9293 for a host hold of the log.** -/
theorem redial_rules : HostRules (hostConfig 0).host.mmsSAtOpen redial conns (hostConfig 0).host.dropListenSynFin := by
  refine ⟨fun i ev at_ => ?_, ⟨fun i nm x at_ ⟨t, la, is⟩ => ?_, fun i t l la at_ => ?_⟩, fun i nm₁ nm₂ p other has₁ has₂ => ?_,
    fun i nm x t l b r p at_ _ _ nm' other has => ?_, fun nm _ idx c at_ _ listens => ?_, ?_, fun i nm x t at_ is => ?_,
    (cookieOpensOk_none_iff _ _).mpr fun i nm x e at_ is => ?_⟩
  · obtain ⟨-, e, inside, rfl⟩ | ⟨-, e, inside, rfl⟩ := of_redial at_ <;>
      simp only [givenUp, again, List.mem_cons, List.not_mem_nil, or_false] at inside
    · rcases inside with rfl | rfl | rfl | rfl | rfl <;> trivial
    · rcases inside with rfl | rfl | rfl <;> trivial
  · obtain ⟨-, e, inside, same⟩ | ⟨-, e, inside, same⟩ := of_redial at_ <;> cases same <;> cases is <;> simp [givenUp, again] at inside
  · obtain ⟨-, e, -, same⟩ | ⟨-, e, -, same⟩ := of_redial at_ <;> cases same
  · exact other ((holder has₁).trans (holder has₂).symm)
  · refine other ((holder has).trans ?_)
    obtain ⟨early, e, -, same⟩ | ⟨late, e, -, same⟩ := of_redial at_ <;> cases same
    · exact ite_eq_left early
    · exact ite_eq_right (Nat.not_lt.mpr late)
  · have has := List.mem_of_getElem? at_
    match nm with
    | 1 | 2 => obtain rfl := List.mem_singleton.mp has; exact absurd listens (by decide +kernel)
    | 0 | n + 3 => cases has
  · have sorted : (redial.map HostEv.time).Pairwise fun a b => ∀ ta tb, a = some ta → b = some tb → ta ≤ tb := by
      rw [show redial.map HostEv.time = [some 0, some 0, some 0, some 5, some 5, some 10000, some 10000, some 10000] from rfl]
      simp
    exact List.pairwise_map.mp sorted
  · obtain ⟨-, e, inside, same⟩ | ⟨-, e, inside, same⟩ := of_redial at_ <;> cases same <;> cases is <;> simp [givenUp, again] at inside
  · obtain ⟨-, e, -, same⟩ | ⟨-, e, -, same⟩ := of_redial at_ <;> cases same <;> cases is

/-- **RFC 9293 allows the host's log.** -/
theorem redial_reads : HostReads hostConfig 0 0 ecfg redial conns := by
  refine ⟨fun nm named => ?_, redial_rules⟩
  obtain rfl | rfl : nm = 1 ∨ nm = 2 := by simpa [redial, givenUp, again, names] using named
  · exact record_reads givenUp_ok (by decide) (fits _ (.head _)) (by decide +kernel) (by simp [givenUp])
  · exact record_reads again_ok (by decide) (fits _ (.tail _ (.head _))) (by decide +kernel) (by simp [again])

/-- No TIME-WAIT was handed on. -/
theorem not_handed {nm : Nat} {c : Inc Unit} (single : conns nm = [c]) : hostHandedOff redial conns nm c = false := by
  refine Bool.eq_false_iff.mpr fun handed => ?_
  rw [hostHandedOff, single, R3Witnesses.incPriorLens_singleton_self] at handed
  obtain ⟨h⟩ := hostHandedOffAtOffset_receipt.mp (by simpa using handed : hostHandedOffAtOffset redial conns nm 0 c = true)
  have is := h.receives
  obtain ⟨-, e, inside, same⟩ | ⟨-, e, inside, same⟩ := of_redial h.atRecipient <;> rw [(HostEv.conn.inj same).2] at is <;> cases is <;>
    simp [givenUp, again] at inside

def secondSyn : Tx := sent 10000 2048 againOctets synOptions

theorem givenUp_first : FirstSyn redial conns 1 (dialOf givenUp) (givenUp.take 2) (sent 0 2048 synOctets synOptions) where
  named := by decide
  has := .head _
  fresh := rfl
  notHanded := not_handed rfl
  noCookie := rfl
  sent := ⟨sendMore, by simp [dialOf, givenUp, Conn.log, entries, prefixes, prefixesAux]⟩
  syn := by decide +kernel
  unsent := by decide +kernel

theorem again_first : FirstSyn redial conns 2 (dialOf again) (again.take 2) secondSyn where
  named := by decide
  has := .head _
  fresh := rfl
  notHanded := not_handed rfl
  noCookie := rfl
  sent := ⟨sendMore, by simp [dialOf, again, secondSyn, Conn.log, entries, prefixes, prefixesAux]⟩
  syn := by decide +kernel
  unsent := by decide +kernel

/-- **What `FirstSyn.number_moves` asks is so of these two.** -/
theorem redial_moves : (sent 0 2048 synOctets synOptions).seg.header.seq ≠ secondSyn.seg.header.seq :=
  givenUp_first.number_moves redial_reads (fun _ => rfl) again_first ⟨rfl, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel)

end StackAccept.OnePair

#print axioms StackAccept.OnePair.redial_moves
