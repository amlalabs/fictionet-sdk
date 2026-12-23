import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllIdle

/-! # Every native `pull_all` on the history of every public SEND

`publicSource_pull_did` is the law of one pull, owed or not. The loop is
`udp_pull_all_drain`, which takes that law as a premise. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- One native pull from any reached history. -/
theorem publicSource_pull_did (storage : UdpStorageLaws (udpMemOf udp)) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {history : PublicSourceHistory} {set : Socks} {u' : UdpState} {now : U64} {p : layer.Pulled Ab}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (run : udpPull (udpMemOf udp) set.udp.udp now = ok (p, u')) :
    ∃ left after, PublicSourcePullDid (udpMemOf udp) c₀ facts₀ n now history set.udp.udp p left after u' := by
  cases owed : set.udp.udp.send_error with
  | none => exact publicSource_idle_pull_did storage sendFacts initial owed run
  | some why => exact publicSource_owed_pull_did storage initial owed run

/-- The last pull of a loop leaves nothing owed. -/
private theorem last_free {H L : Type} {mem : memory.Memory UM U P Rows Addr} {now : U64} {single : Bool}
    {Did : H → UdpState → layer.Pulled Ab → List L → H → UdpState → Prop}
    (one : ∀ {h u left h' u'}, Did h u .Nothing left h' u' → u'.send_error = none) {h h' : H} {u out : UdpState}
    {reads : List (layer.Pulled Ab × UdpState)} {lefts : List L}
    (drain : UdpPullDrain mem now single Did h u reads lefts h' out) : out.send_error = none := by
  induction drain with
  | last _ _ did => exact one did
  | step _ _ _ _ ih => exact ih

/-- Every native `pull_all` that returns, from any reached history. Lane 172's
`pulled`, whose premise `asked` is not needed. -/
theorem publicSource_pull_all_on_rows (storage : UdpStorageLaws (udpMemOf udp))
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {now : U64} {history : PublicSourceHistory} {before : Socks}
    {us : UdpSocks} (initial : history.OnRows udp c₀ facts₀ n before)
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp before.udp now = ok (handed, us)) :
    ∃ final, PublicSourcePulledAll udp c₀ facts₀ n now history before.udp final us ∧
      final.OnRows udp c₀ facts₀ n { before with udp := us } ∧
      ∃ ordinary log, final.ordinary = history.ordinary ++ ordinary ∧ final.log = history.log ++ log := by
  have count : (udpMemOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.count before.udp.udp.rows = ok n := by
    obtain ⟨_, _, _, st⟩ := initial; exact st.body.count
  rcases udp_pull_all_drain (At := fun history u => history.OnState (udpMemOf udp) c₀ facts₀ n u)
      (Did := PublicSourcePullDid (udpMemOf udp) c₀ facts₀ n now)
      (fun {history u u' p} (at_ : history.OnState (udpMemOf udp) c₀ facts₀ n u) read => by
        obtain ⟨left, after, did⟩ := publicSource_pull_did (set := { before with udp := { before.udp with udp := u } })
          storage sendFacts at_ read
        exact ⟨left, after, did, did.at_⟩) initial run with
    ⟨fast, rfl⟩ | ⟨slow, rows, reads, lefts, final, frame, count', pulls, at_⟩
  · exact ⟨history, .fast fast, initial, [], [], (List.append_nil _).symm, (List.append_nil _).symm⟩
  · obtain rfl : rows = n := Library.ok_inj (count'.symm.trans count)
    have totals := pulls.total (Total := PublicSourcePullTotals (udpMemOf udp)) (fun did => did.total)
      fun first next => first.join next
    have free := last_free (fun {history u left after u'} did => by
      cases did.step with
      | idle _ _ _ _ _ empty => exact empty
      | owed _ answer => cases answer) pulls
    have paid : final.refusal = none := by
      obtain ⟨_, _, _, st⟩ := at_
      exact (st.body.free free).1
    obtain ⟨ordinary, log, ran, logged, _⟩ := totals.grown
    exact ⟨final, .loop slow frame pulls totals free paid, at_, ordinary, log, ran, logged⟩

/-- Every entry queued before went exactly one way. -/
theorem PublicSourcePullTotals.fate {mem : memory.Memory UM U P Rows Addr} {history final : PublicSourceHistory}
    {u out : Udp UM U P Rows Addr} {answers : List (layer.Pulled Ab)} {lefts : List PublicSourcePullLeft}
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    (initial : history.OnState mem c₀ facts₀ n u) {e : PublicSourceEntry} (queued : e ∈ history.entries) :
    PublicSourcePullFate history final lefts e := by
  obtain ⟨_, _, _, st⟩ := initial
  by_cases gone : e.pos < publicSourceLeftCount lefts e.slot
  · have turn := List.getElem?_eq_getElem (show e.pos < (publicSourceLeftAt lefts e.slot).length from gone)
    exact .left _ turn ((totals.order _ _ _ turn).trans (publicSourceOccAt_of_mem st.body.ordered queued))
  · have le := Nat.le_of_not_lt gone
    have member : (e.at_ (e.pos - publicSourceLeftCount lefts e.slot)).place ∈ final.entries.map (·.place) := by
      rw [totals.entries]
      refine List.mem_map_of_mem (mem_publicSourceAfterDrops.mpr ?_)
      rw [PublicSourceEntry.at_pos, PublicSourceEntry.at_slot, PublicSourceEntry.at_at, Nat.sub_add_cancel le,
        e.at_self]
      exact queued
    obtain ⟨e', here, same_⟩ := List.mem_map.mp member
    have occ : e'.occ = e.occ := (congrArg Prod.fst same_).trans (e.at_occ _)
    have pos : e'.pos = e.pos - publicSourceLeftCount lefts e.slot := (congrArg Prod.snd same_).trans (e.at_pos _)
    refine .kept e' here occ (by omega) fun first => ?_
    rw [totals.lookups]
    exact ite_eq_left (by omega)

#print axioms publicSource_pull_all_on_rows
#print axioms PublicSourcePullTotals.fate

end StackGlue.Poll
