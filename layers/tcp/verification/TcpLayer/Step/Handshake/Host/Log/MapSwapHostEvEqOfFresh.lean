import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostLog

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

theorem awaitsAt_snoc_active {M : Type} (nm : Nat) (l : List (HostEv M)) (x : Tagged M)
    (port : UInt16) (remote : Lookup.Socket AddressesRoutes.Address)
    (ho : x.ev.isOpen = true) (hop : x.opens = some (.active port remote)) :
    awaitsAt nm (l ++ [.conn nm x]) = awaitsAt nm l := by
  unfold awaitsAt
  rw [subLog_snoc_eq, List.filterMap_append]
  simp [ho, hop]

theorem names_map_swapHostEv {M : Type} (a b : Nat) (l : List (HostEv M)) :
    names (l.map (swapHostEv a b)) = (names l).map (swapId a b) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [swapHostEv, names, ih]

theorem subLog_map_swapHostEv {M : Type} (a b nm : Nat) (l : List (HostEv M)) :
    subLog nm (l.map (swapHostEv a b)) = subLog (swapId a b nm) l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [List.map_cons, swapHostEv, subLog]
      have hiff : swapId a b n = nm ↔ n = swapId a b nm := by
        constructor
        · intro h; rw [← h, swapId_invol]
        · intro h; rw [h, swapId_invol]
      by_cases h : swapId a b n = nm
      · have h' := hiff.mp h; simp [h, h', ih, swapId_invol]
      · have h' : n ≠ swapId a b nm := fun hc => h (hiff.mpr hc)
        simp [h, h', ih]
    | _ => simp [swapHostEv, subLog, ih]

theorem awaitsAt_map_swapHostEv {M : Type} (a b nm : Nat) (l : List (HostEv M)) :
    awaitsAt nm (l.map (swapHostEv a b)) = awaitsAt (swapId a b nm) l := by
  simp [awaitsAt, subLog_map_swapHostEv]

theorem recordAt_map_swapHostEv {M : Type} (a b nm : Nat)
    (cs : Nat → List (Inc M)) (l : List (HostEv M)) :
    recordAt (fun n => cs (swapId a b n)) (l.map (swapHostEv a b)) nm =
      recordAt cs l (swapId a b nm) := by
  simp [recordAt, subLog_map_swapHostEv, awaitsAt_map_swapHostEv]

theorem tsForNewAt_map_swapHostEv {M : Type} (a b nm : Nat)
    (cs : Nat → List (Inc M)) (l : List (HostEv M)) :
    tsForNewAt (fun n => cs (swapId a b n)) (l.map (swapHostEv a b)) nm =
      tsForNewAt cs l (swapId a b nm) := by
  simp [tsForNewAt, subLog_map_swapHostEv]

theorem held_map_swapHostEv {M : Type} (a b : Nat)
    (cs : Nat → List (Inc M)) (l : List (HostEv M)) :
    held (fun n => cs (swapId a b n)) (l.map (swapHostEv a b)) = held cs l := by
  unfold held
  rw [names_map_swapHostEv, List.flatMap_map, List.flatMap_map]
  congr 1
  · apply List.flatMap_congr; intro n _
    simp [recordAt_map_swapHostEv, swapId_invol]
  · apply List.flatMap_congr; intro n _
    simp [recordAt_map_swapHostEv, swapId_invol]

/- `HostReads` is not kept by swapping two record IDs across a host log: the stale-offer and
hand-off readings pick the listener with the lowest record ID (`firstMatchingListener`), so
with two records listening for one pair the swap changes which of them is read. -/

/-- Any event in a valid `HostReads` prefix `pre` whose names avoid `{a, b}` is
unchanged by `swapHostEv a b`. -/
theorem map_swapHostEv_eq_of_fresh {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {pre : List (HostEv M)} {cs : Nat → List (Inc M)} (a b : Nat)
    (hreads : HostReads cfgOf secret tolPpm cfg pre cs cookies)
    (ha : a ∉ names pre) (hb : b ∉ names pre) :
    pre.map (swapHostEv a b) = pre := by
  have heq : ∀ (i : Nat) (e : HostEv M), pre[i]? = some e → swapHostEv a b e = e := by
    intro i e hi
    cases e with
    | conn nm x =>
      have hmem := mem_names_of_getElem?_conn hi
      have hna : nm ≠ a := fun h => ha (h ▸ hmem)
      have hnb : nm ≠ b := fun h => hb (h ▸ hmem)
      simp [swapHostEv, swapId, hna, hnb]
    | listen t nm arr r =>
      have hev := hreads.2.1 i (.listen t nm arr r) hi
      obtain ⟨-, -, -, l, -, hhold, -⟩ := hev
      have hmem : nm ∈ names pre := by
        apply mem_names_take (i := i)
        unfold Holds recordAt stateOf at hhold
        cases hc : current (cs nm) (subLog nm (pre.take i)).length with
        | none => rw [hc] at hhold; simp at hhold
        | some p =>
          rcases p with ⟨c, lv⟩
          rw [hc] at hhold; dsimp only at hhold
          split at hhold
          · simp at hhold
          · split at hhold
            · split at hhold
              · cases haw : awaitsAt nm (pre.take i) with
                | none => rw [haw] at hhold; simp at hhold
                | some w => exact mem_names_of_awaitsAt_some haw
              · split at hhold <;> simp at hhold
            · simp at hhold
      have hna : nm ≠ a := fun h => ha (h ▸ hmem)
      have hnb : nm ≠ b := fun h => hb (h ▸ hmem)
      simp [swapHostEv, swapId, hna, hnb]
    | _ => rfl
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases hi : pre[i]? with
  | none => rfl
  | some e => simp [heq i e hi]

end TcpLayerTopHandshakeHostLog
