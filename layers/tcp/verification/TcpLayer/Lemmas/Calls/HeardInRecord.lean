import RfcFormTcpHeldReadingsBase
import RfcFormTcpHost.Facts1
import TcpLayer.Inv.TopInv.RowDefs.EcnHoldStart
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.NoProcEcn

/-! # A hold of an ECN-Echo needs two segments of the peer on the record

A connection log has at most the segments its record received (`heard_in_record`): what a reopened log carries from the
log before it is one segment that ended that log. An ECN-Echo starts a hold only after the peer's SYN agreed on ECN
(RFC 3168 section 6.1.1), so it is a second segment (`EchoHoldsUntil.heard_twice`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpProtoSpec.HostForm.PrivateHelpers (rxs_append')

set_option autoImplicit false

namespace TcpLayerCalls

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {tl : List (Tagged Message)} {zs : List (Inc Message)} {stale : Inc Message → Nat → List (Option Bool)}
  {handed : Inc Message → Bool}

/-- The segments a record received. -/
def heard (tl : List (Tagged Message)) : List Rx := rxs (proj (entries (tl.map Tagged.ev)))

theorem heard_in_record (reads : RecReads cfgOf secret tolPpm cfg tl zs stale handed) (clean : AllListenStartClean zs)
    {z : Inc Message} (member : z ∈ zs) : (rxs z.proto).length ≤ (heard tl).length := by
  have own (z : Inc Message) : rxs z.proto = rxs (proj (entries z.carried)) ++ rxs (pevs z) := by
    rw [proto_eq_carried_append_pevs, rxs_append']
  have first : ∀ (k : Nat) (z : Inc Message), zs[k]? = some z →
      (rxs z.proto).length ≤ (rxs (((zs.take (k + 1)).map pevs).flatten)).length := by
    intro k
    induction k with
    | zero =>
      intro z place
      rw [own, (first_of_recReads reads place).2, List.take_add_one, place]
      simp [entries, proj, rxs]
    | succ k ih =>
      intro z place
      have inside : k < zs.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1
      have before := List.getElem?_eq_getElem inside
      obtain ⟨b, ⟨-, next, carried⟩, -⟩ := follows_at none _ k _ z reads.2.1 before place
      have more := ih _ before
      rw [List.take_add_one, place, List.map_append, List.flatten_append, rxs_append', own, List.length_append,
        List.length_append]
      have last : ((Option.some z).toList.map pevs).flatten = pevs z := by simp
      rw [last]
      refine Nat.add_le_add_right ?_ _
      cases start : z.start with
      | fresh => rw [carried_proj_nil reads clean place (.inl start)]; exact Nat.zero_le _
      | listen => rw [carried_proj_nil reads clean place (.inr start)]; exact Nat.zero_le _
      | resumed => simp only [start] at carried
      | reopened =>
        simp only [start] at next carried
        obtain ⟨_, _, _, -, -, is⟩ := carried
        obtain ⟨r, ends, -⟩ := nextStart_reopened _ b (next.resolve_right nofun).symm
        have one : r ∈ rxs zs[k].proto := List.mem_filterMap.mpr ⟨_, List.mem_of_getLast? ends, rfl⟩
        rw [is, reopenCarried_proj]
        exact (List.length_pos_of_mem one).trans_le more
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  refine (first k z place).trans ?_
  unfold heard
  rw [reads.ownEvents, proj_entries_flatten]
  conv_rhs =>
    rw [← List.take_append_drop (k + 1) zs, List.map_append, List.flatten_append, rxs_append', List.length_append]
  exact Nat.le_add_right _ _

end TcpLayerCalls

namespace TcpLayerEcnEcho

variable {Message : Type} {p : RtoProfile} {a : Agreed} {tr : List (Entry Message)} {ends : Rat}

/-- The peer sent the SYN that agreed on ECN, and then the echo. -/
theorem EchoHoldsUntil.heard_twice (held : EchoHoldsUntil p a tr ends) : 2 ≤ (rxs (proj tr)).length := by
  obtain ⟨i, x, m, at_, ⟨⟨-, -, may, -⟩, -⟩, -⟩ := held
  have syn : 0 < (rxs (proj (tr.take i))).length := by
    refine List.length_pos_iff.mpr fun none_ => ?_
    rw [TcpLayerTopHandshakeSynSentCrossingSync.ecnMayMark_noProc (fun x inside => nomatch none_ ▸ inside)] at may
    cases may
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
  rw [← List.take_append_drop i tr, List.drop_eq_getElem_cons inside, is, proj_append, rxs_append', List.length_append]
  have echo : 0 < (rxs (proj (.received x m :: tr.drop (i + 1)))).length := by simp [proj, Entry.event?, rxs, Event.rx?]
  omega

end TcpLayerEcnEcho
