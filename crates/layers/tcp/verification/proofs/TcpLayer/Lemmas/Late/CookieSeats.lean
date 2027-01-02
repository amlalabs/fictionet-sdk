import TcpLayer.Lemmas.HandshakeStays.HardIcmp
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.NothingLeft.OpenRow

/-! # A SYN cookie opens a connection in LISTEN, in one go

"three events of one record in a row at one time" (`CookieOpensOk`, RFC 4987 3.6): the rebuilt SYN, the rebuilt SYN,ACK and the ACK
(`OpensAtOnce`). Before them the record is in LISTEN (`listening_before`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {tag : Option Cookie.Tag} {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {nm : Nat}
  {a b : List (Ev Message)}

private theorem split_at {e : Ev Message} (split : (subLog nm log).map Tagged.ev = a ++ e :: b) :
    ∃ i x, log[i]? = some (.conn nm x) ∧ x.ev = e ∧ (subLog nm (log.take i)).map Tagged.ev = a ∧
      (subLog nm (log.drop (i + 1))).map Tagged.ev = b := by
  obtain ⟨x, atX, is⟩ : ∃ x, (subLog nm log)[a.length]? = some x ∧ x.ev = e := by
    rw [← Option.map_eq_some_iff, ← List.getElem?_map, split]
    simp
  obtain ⟨i, atI, len⟩ := subLog_index atX
  obtain ⟨inside, there⟩ := List.getElem?_eq_some_iff.mp atI
  have parts : subLog nm log = subLog nm (log.take i) ++ x :: subLog nm (log.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i log, List.drop_eq_getElem_cons inside, there, subLog_append]
    simp [subLog]
  rw [parts, List.map_append, List.map_cons, is] at split
  obtain ⟨front, rest⟩ := List.append_inj split (by rw [List.length_map, len])
  exact ⟨i, x, atI, is, front, (List.cons.inj rest).2⟩

/-- A SYN cookie opens a connection in one go: right after the rebuilt SYN come the rebuilt SYN,ACK and the ACK. -/
structure OpensAtOnce (tl : List (Tagged Message)) : Prop where
  acked : ∀ a r m b, tl.map Tagged.ev = a ++ .rebuilt (.received r m) :: b →
    ∃ s sm y my rest, b = .rebuilt (.sent s sm) :: .entry (.received y my) :: rest
  opened : ∀ a s m b, tl.map Tagged.ev = a ++ .rebuilt (.sent s m) :: b → ∃ front r more, a = front ++ [.rebuilt (.received r more)]

theorem OpensAtOnce.of_host (opens : CookieOpensOk tag log cs) : OpensAtOnce (subLog nm log) := by
  constructor <;> intro a s m b split <;> obtain ⟨i, x, atI, is, front, rest⟩ := split_at split
  · obtain ⟨_, _, _, s, sm, y, my, _, _, _, _, -, -, -, next, last, -⟩ := opens.1 i nm x _ _ atI is
    obtain ⟨one, is₁⟩ := List.getElem?_eq_some_iff.mp next
    obtain ⟨two, is₂⟩ := List.getElem?_eq_some_iff.mp last
    exact ⟨s, sm, y, my, _, by
      rw [← rest, List.drop_eq_getElem_cons one, is₁, List.drop_eq_getElem_cons two, is₂]; simp [subLog]; rfl⟩
  · rcases opens.2 i nm x _ atI is with ⟨_, _, no⟩ | ⟨_, _, -, late, x', r, more, before, is'⟩
    · cases no
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt late
    rw [Nat.zero_add, Nat.add_sub_cancel] at before
    obtain ⟨inside, there⟩ := List.getElem?_eq_some_iff.mp before
    exact ⟨_, r, more, by
      rw [← front, Nat.zero_add, ← List.take_concat_get' _ _ inside, there, subLog_append, List.map_append]
      simp [subLog, is']; rfl⟩

/-- A connection that a cookie opens was in LISTEN: it has taken no SYN before and is no active OPEN's. -/
theorem listening_before {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {s : Inc Message → Nat → List (Option Bool)} {h : Inc Message → Bool} (opens : CookieOpensOk tag log cs)
    (record : RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm) s h) {z : Inc Message} (inside : z ∈ cs nm)
    {u w : List (Ev Message)} {r : Rx} {m : RecvMore} (split : z.own = u ++ .rebuilt (.received r m) :: w) :
    (peerSyn (proj (entries u))).isSome = false ∧ activeOpen (z.carried ++ u) = false := by
  obtain ⟨_, atZ⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨i, x, atI, is, -, there⟩ := TcpLayerHandshakeStays.event_at record atZ split
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, listens, -⟩ := opens.1 i nm x r m atI is
  unfold Holds recordAt stateOf at listens
  rw [there] at listens
  refine ⟨Bool.eq_false_iff.mpr fun known => ?_, Bool.eq_false_iff.mpr fun active => ?_⟩
  rotate_left
  · dsimp only at listens
    rw [TcpLayerNothingLeft.dialled_not_listens active, active] at listens
    revert listens
    repeat' split
    all_goals simp_all
  have known : (peerSyn (proj (entries (z.carried ++ u)))).isSome = true := by
    unfold peerSyn at known ⊢
    rw [entries_append, proj_append]
    simp only [rxs, List.filterMap_append, List.find?_append, Option.isSome_or]
    simp only [rxs] at known
    rw [known, Bool.or_true]
  have : phase z.agreed (proj (entries (z.carried ++ u))) ≠ .start := by
    unfold phase; split <;> simp_all
  simp only [beq_iff_eq, this, ↓reduceIte] at listens
  split at listens <;> cases listens

end TcpLayerLate
