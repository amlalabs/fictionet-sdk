import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupFailed

/-! # Link starts to look up the next hop of the chosen row's first entry

The one native call `waiting_for_v6`. The entry stays first on its row with its
octets, source and DF mode, and its row now waits for the token Link gave. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Native

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem wait_started {mem : memory.Memory UM U P Rows Addr} {u u' : UdpState} {sock : Socket U P} {hop : U64}
    (w : UdpSendRowWritten mem u u' u.chosen sock { sock with wait_v6 := .Resolving hop }) :
    UdpWaitStarted mem u u' hop := ⟨w.fields, w.count, ⟨sock, w.read, w.written⟩, w.other⟩

end Native

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- Link starts to look up the next hop of `e`, the first entry of the chosen row. -/
theorem publicSource_waiting_entry_on_rows (storage : UdpStorageLaws (udpMemOf udp))
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {e : PublicSourceEntry} {hop : U64}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (queued : e ∈ history.entries) (head : e.pos = 0) (ipv6 : e.occ.isV6)
    (chosen : set.udp.udp.chosen = e.slot) (run : udpWaitingV6 (udpMemOf udp) set.udp.udp hop = ok u') :
    UdpWaitStarted (udpMemOf udp) set.udp.udp u' hop ∧
      (history.next [] [.lookup (.waits e.occ (e.sendSource set.udp.udp) hop)] (history.entries.map (·.settled))
        history.refusal (history.lookups.set e.slot (.resolving hop))).OnRows udp c₀ facts₀ n
          { set with udp := { set.udp with udp := u' } } := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨inside, sock, read⟩ := st.body.present e queued
  obtain ⟨es, met, pay, queue⟩ := (st.body.fifo _ sock inside read).tx
  obtain ⟨m, get, _⟩ := queue.tracked e queued rfl
  have live : sock.tx.len ≠ 0#usize := fun empty => by
    have none_ : es = [] := List.eq_nil_of_length_eq_zero (by rw [← queue.view.len, empty]; rfl)
    rw [none_] at get; cases get
  obtain ⟨written, next⟩ := PublicSourceState.waits_entry storage
    (st.moved st.body.settled rfl rfl (fun _ _ h => h) st.checks) queued head chosen ipv6
    (by rw [chosen]; exact read) live run
  have waits := logged.settled.waits (List.mem_map_of_mem (f := (·.settled)) queued) (e.settled_pos.trans head)
    (e.sendSource set.udp.udp) hop
  rw [e.settled_slot, e.settled_occ] at waits
  exact ⟨wait_started written, PublicSourceHistory.extended_quiet
    (waits := [.waits e.occ (e.sendSource set.udp.udp) hop]) rfl rfl waits next⟩

/-- The same when the first entry of the chosen row is an ordinary packet. -/
theorem publicSource_waiting_ordinary_on_rows (storage : UdpStorageLaws (udpMemOf udp))
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {m : Meta} {hop : U64}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (ordinary : publicSourceAt history.entries set.udp.udp.chosen 0 = false)
    (first : Udp.first (udpMemOf udp) set.udp.udp set.udp.udp.chosen = ok (some m))
    (ipv6 : ∃ a, m.remote = .V6 a) (run : udpWaitingV6 (udpMemOf udp) set.udp.udp hop = ok u') :
    UdpWaitStarted (udpMemOf udp) set.udp.udp u' hop ∧
      (history.next [udpWaitingEvent hop] (publicLayerLog [.waiting hop.val])
        (history.entries.map (·.settled)) history.refusal history.lookups).OnRows udp c₀ facts₀ n
          { set with udp := { set.udp with udp := u' } } := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨sock, read, top⟩ : ∃ sock, (udpMemOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row
      set.udp.udp.rows set.udp.udp.chosen = ok (some sock) ∧
        Queue.front (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
          (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) := by
    cases (first_effect (udpMemOf udp) _ _ _).mp first with
    | socket read top => exact ⟨_, read, top⟩
  have inside : set.udp.udp.chosen.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (laws.past _ _ _ st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨es, met, pay, queue⟩ := (st.body.fifo _ sock inside read).tx
  have live : sock.tx.len ≠ 0#usize := fun empty => by
    unfold Queue.front at top; simp only [empty, ↓reduceIte] at top; cases Library.ok_inj top
  cases es with
  | nil => exact (live (UScalar.eq_of_val_eq (by simpa using queue.view.len))).elim
  | cons m' rest =>
  obtain rfl : m' = m := Option.some.inj (Library.ok_inj ((front_view
    (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    queue.view).symm.trans top))
  obtain ⟨earlier, packet, later, split, head, _, sent, _⟩ := st.body.ordinary_front inside ordinary read queue.view
  have v6 : packet.request.destination.isV4 = false := by
    obtain ⟨a, remote⟩ := ipv6
    rw [← sent.destination, remote]; rfl
  have written := udp_waiting_written laws read live run
  refine ⟨wait_started written, ?_⟩
  have step : RetainedUdpEvent.step facts₀ c₀ q (udpWaitingEvent hop)
      (udpRunWaiting q (earlier ++ (set.udp.udp.chosen, udpPacketWaiting packet hop) :: later)) := by
    have recorded : Udp.Host.ResolutionStep q.res.pending (.waiting hop.val)
        ((earlier ++ (set.udp.udp.chosen, udpPacketWaiting packet hop) :: later).map Prod.snd) := by
      rw [← st.body.queueMap, split, List.map_append, List.map_append, List.map_cons, List.map_cons]
      exact .waiting (.wait _ _ packet v6)
    exact ⟨rfl, st.body.agrees, recorded.keeps_taken.trans st.body.agrees, rfl, recorded⟩
  have ran := Rfc.Runs.snoc st.run step
  have whole := st.body
  rw [split] at whole
  have body := (whole.ordinary_waits inside ordinary head live written).settled
  have next : PublicSourceState (udpMemOf udp) c₀ facts₀ n u' (history.ordinary ++ [udpWaitingEvent hop])
      (history.log.model ++ [PublicUdpHistoryItem.layerEvent (.waiting hop.val)])
      (udpRunWaiting q (earlier ++ (set.udp.udp.chosen, udpPacketWaiting packet hop) :: later))
      (earlier ++ (set.udp.udp.chosen, udpPacketWaiting packet hop) :: later) (history.entries.map (·.settled))
      history.lookups history.refusal :=
    ⟨ran, publicUdpReading_append_layer (step := [.waiting hop.val]) st.kept ⟨_, ran⟩ rfl rfl .nil .nil,
      by rw [written.fields]; exact st.notUnfit,
      body.with_ups (handlePort_layer_quiet _ (step := [.waiting hop.val]) rfl),
      fun free => (st.slotSound (by rw [written.fields] at free; exact free)).waiting step.2,
      fun free => st.lookupSound (by rw [written.fields] at free; exact free),
      st.checks.written written (show UdpRowChecksTrue _ sock from st.checks _ _ read)⟩
  exact PublicSourceHistory.extended (items := [.waiting hop.val]) (publicLayerLog_model _).1
    (publicLayerLog_model _).2 (logged.settled.more []) next

#print axioms publicSource_waiting_entry_on_rows
#print axioms publicSource_waiting_ordinary_on_rows

end StackGlue.Poll
