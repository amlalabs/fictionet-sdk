import UdpLayer.Inv.Sim.Ports
import UdpLayer.Lemmas.Sim.Sockets
import UdpLayer.Effect.Call
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Effect.SocketClose

/-! # Close keeps `Sim`

`close_sim`: a close is `rfc/udp`'s close of the receive port its handle
names: the port goes, and the datagrams held for it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem handle_closed (ups : List Up') (hd : Usize) (out : Slice U8) (j : Usize) :
    handlePort (ups ++ [.answer (some (.Closed hd), out)]) j =
      if hd = j then nullPort else handlePort ups j := by
  rw [handlePort_append]

variable {mem} in
/-- Closing what is no receive port changes nothing of the host. -/
theorem close_null
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) :
    (Udp.Host.State.mk (q.host.ports.erase nullPort)
      (q.host.held.filter (fun h => h.port != nullPort))
      q.host.sent (q.host.bootstrap.filter (fun p => p != nullPort))) = q.host := by
  have h1 : q.host.ports.erase nullPort = q.host.ports :=
    List.erase_of_not_mem (fun h => port_ne_zero hs h rfl)
  have h2 : q.host.held.filter (fun h => h.port != nullPort) = q.host.held := by
    rw [List.filter_eq_self]
    intro h hm
    simpa using port_ne_zero hs (hs.heldPorts h hm)
  have h3 : q.host.bootstrap.filter (fun p => p != nullPort) = q.host.bootstrap := by
    rw [List.filter_eq_self]
    intro p hm
    obtain ⟨i, s', hbat', rfl⟩ := (hs.boot.ports p).1 hm
    have h0 := hbat'.bound
    have : portOfSock s' ≠ nullPort := by
      intro e
      exact h0 (UScalar.eq_of_val_eq (congrArg Udp.Host.ReceivePort.port e))
    simpa using this
  rw [h1, h2, h3]

variable {mem} in
/-- Nor of the sockets. -/
theorem close_no_socket {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) :
    q.sockets.close nullPort = q.sockets := by
  refine (List.map_congr_left fun memory held => ite_eq_right fun holds => ?_).trans (List.map_id _)
  obtain ⟨slot, at_⟩ := List.mem_iff_getElem?.mp held
  obtain ⟨_, sock, _, bound, is⟩ := hs.bound_at laws at_ holds
  exact bound.bound (UScalar.eq_of_val_eq (congrArg Udp.Host.ReceivePort.port is).symm)

/-- A close is `rfc/udp`'s close of the receive port its handle names: the
port goes, and the datagrams held for it. -/
theorem close_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x s', Returns (Udp.call mem s now (.Close hd) out) (x, s', out)
      (∃ host', HostAnswer mem c q.host (.close (handlePort ups hd)) .closed host' (x, out) s'
        { q with host := host', sockets := q.sockets.close (handlePort ups hd) } ups n) := by
  obtain ⟨o, back, hrowAt⟩ := hRows.law.agree s.rows hd
  have hro := hrowAt.row
  have hrm := hrowAt.row_mut
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hupj : ∀ j, j ≠ hd → handlePort (ups ++ [.answer (some (.Closed hd), out)]) j =
      handlePort ups j := fun j hj => by rw [handle_closed, ite_eq_right (Ne.symm hj)]
  have hupd : handlePort (ups ++ [.answer (some (.Closed hd), out)]) hd = nullPort := by
    rw [handle_closed, ite_eq_left rfl]
  rcases o with _ | s0
  · -- No row: nothing changes.
    have hback := hRows.none_back s.rows hd back hrm
    have hnull : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Closed hd), s,
        { returns := by rw [UdpEffect.call_close_none now out hrm, hback],
          after := ⟨_, { step := rfl, answer := rfl, sim := ?_ }⟩ }⟩
    rw [hnull, close_null hs, close_no_socket hs hRows]
    exact sim_ups hs (fun j => by
      by_cases e : j = hd
      · subst e; rw [hupd, hnull]
      · exact hupj j e)
  · have hn : hd.val < n.val := by
      by_cases h : hd.val < n.val
      · exact h
      · rw [hRows.past s.rows n hd hs.count (by omega)] at hro; simp at hro
    have hrows := hRows.law.write s.rows hd s0 back hrm
    have h0 := hg hd s0 hn hro
    obtain ⟨es, met, pay, hrq⟩ := h0.rx
    have hv := hrq.view
    have hdg := hrq.datagrams
    have hes0 := hrq.unbound
    have hheld := hrq.held
    obtain ⟨hcl, hv'⟩ := clear_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
    set s1 : Socket M P := UdpQueue.closed s0 with hs1
    have sizes : SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst s0.rx s1.rx :=
      .of_reads hv.hmeta hv.hpay hv'.hmeta hv'.hpay rfl rfl
    have hclose : Socket.close mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 = ok s1 :=
      UdpQueue.close_eq _ _ _ _ s0
    have hcall : Udp.call mem s now
        (.Close hd) out = ok (some (.Closed hd), { s with rows := back (some s1) }, out) :=
      UdpEffect.call_close_some now out hrm
    have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) j =
        if j = hd then ok (some s1) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j := (hrows s1).2
    -- The row is unbound after, its receive queue empty.
    have hrowd : ∀ q' : Udp.Host.Run,
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q' (ups ++ [.answer (some (.Closed hd), out)]) hd s1 (g hd.val) := by
      intro q'
      refine { h0 with
               handle := (by rw [hupd]; simp [s1]),
               rx := ⟨[], met, pay, { hrq with view := hv', datagrams := (by simp), unbound := (fun _ => rfl), held := (fun h => absurd rfl h) }⟩ }
    by_cases hp0 : s0.port = 0#u16
    · -- An unbound socket: the host does not change.
      have hnull : handlePort ups hd = nullPort := by rw [h0.handle]; simp [hp0]
      refine ⟨_, _, { returns := hcall, after := ⟨_, { step := rfl, answer := rfl, sim := ?_ }⟩ }⟩
      rw [hnull, close_null hs, close_no_socket hs hRows]
      refine sim_frame hs [.rows] [.handles] (by sim_same) (by sim_kept) ?_
      sim_rest
      case waits => exact hs.waits.write hRows hro hrm id
      case count => exact by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows =
                      back (some s1) from rfl, (hrows s1).1, hs.count]
      case sockets => 
        simpa using hs.sockets.replaced (change := id) hro hrow' fun is =>
          { rx := is.rx.same_ sizes, tx := is.tx, port := is.port.trans (by simp [hp0, s1]), least := is.least
            bound := absurd rfl }
      case' ports => refine fun p' => ?_
      · rw [hs.ports p']
        constructor
        · rintro ⟨j, sj, hbj, rfl⟩
          have hsj := hbj.row
          have hpj := hbj.bound
          have e : j ≠ hd := by
            intro e
            subst e
            rw [hro, Result.ok.injEq, Option.some.injEq] at hsj
            subst hsj
            exact hpj hp0
          refine ⟨j, sj, { hbj with row := ?_ }, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
            from rfl, hrow', ite_eq_right e]
          exact hsj
        · rintro ⟨j, sj, hbj, rfl⟩
          have hj := hbj.lt
          have hsj := hbj.row
          have hpj := hbj.bound
          rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
            from rfl, hrow'] at hsj
          by_cases e : j = hd
          · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right e] at hsj; exact ⟨j, sj, { hbj with row := hsj, bound := hpj }, rfl⟩
      case apart =>
        intro i j si sj hi hj hsi hsj hpi hpj hij
        rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsi hsj
        by_cases ei : i = hd
        · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi; exact absurd rfl hpi
        · by_cases ej : j = hd
          · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right ei] at hsi; rw [ite_eq_right ej] at hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
      case' rows => refine ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
          exact hrowd _
        · rw [ite_eq_right e] at hsj
          exact row_congr (hg j sj hj hsj) rfl (hupj j e)
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · rw [ite_eq_left e] at hsj; simp at hsj
        · rw [ite_eq_right e] at hsj
          obtain ⟨h1, h2⟩ := hgn j hj hsj
          exact ⟨h1, by rw [hupj j e]; exact h2⟩
      case' far => refine fun i hi => ?_
      · rw [hupj i (fun e => by rw [e] at hi; omega)]
        exact hs.far i hi
      case boot => exact boot_close hs.boot hd s0 s1 hro hrow' rfl (fun j sj hj hsj hpj e he => by
                           have := congrArg Udp.Host.ReceivePort.port he
                           simp only [portOfSock, hp0] at this
                           exact hpj (UScalar.eq_of_val_eq this)) (fun p' => ⟨fun hm => ⟨hm, fun he => by
                             obtain ⟨j, sj, hbat, rfl⟩ := (hs.boot.ports _).1 hm
                             have hpj := hbat.bound
                             have := congrArg Udp.Host.ReceivePort.port he
                             simp only [portOfSock, hp0] at this
                             exact hpj (UScalar.eq_of_val_eq this)⟩, fun h => h.1⟩)
    · -- A bound socket: its receive port goes, and what is held for it.
      set p := portOfSock s0 with hpdef
      have hpn : handlePort ups hd = p := by rw [h0.handle]; simp [hp0, hpdef]
      have hpin : p ∈ q.host.ports := (hs.ports p).2 ⟨hd, s0, { lt := hn, row := hro, bound := hp0 }, rfl⟩
      have hother : ∀ j sj, j.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
          j ≠ hd → portOfSock sj ≠ p := by
        intro j sj hj hsj hpj e he
        exact hs.apart j hd sj s0 hj hn hsj hro hpj hp0 e (by rw [he]; exact overlaps_refl p)
      refine ⟨_, _, { returns := hcall, after := ⟨_, { step := rfl, answer := rfl, sim := ?_ }⟩ }⟩
      rw [hpn]
      refine sim_frame hs [.rows] [.ports, .held, .hostBootstrap, .handles, .sockets] (by sim_same) (by sim_kept) ?_
      sim_rest
      case waits => exact hs.waits.write hRows hro hrm id
      case count => exact by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows =
                      back (some s1) from rfl, (hrows s1).1, hs.count]
      case sockets =>
        obtain ⟨memory, at_, is⟩ := hs.sockets.socket hro
        rw [hs.closed hRows at_ (is.port.trans (ite_eq_right hp0))]
        exact hs.sockets.replaced hro hrow' fun is =>
          { rx := is.rx.same_ sizes, tx := is.tx, port := rfl, least := is.least, bound := absurd rfl }
      case' ports => refine fun p' => ?_
      · show p' ∈ q.host.ports.erase p ↔ _
        rw [hs.nodup.mem_erase_iff]
        constructor
        · rintro ⟨hne, hin⟩
          obtain ⟨j, sj, hbj, rfl⟩ := (hs.ports p').1 hin
          have hsj := hbj.row
          have e : j ≠ hd := fun e => by
            subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
          refine ⟨j, sj, { hbj with row := ?_ }, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
            from rfl, hrow', ite_eq_right e]
          exact hsj
        · rintro ⟨j, sj, hbj, rfl⟩
          have hj := hbj.lt
          have hsj := hbj.row
          have hpj := hbj.bound
          rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
            from rfl, hrow'] at hsj
          by_cases e : j = hd
          · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right e] at hsj
            exact ⟨hother j sj hj hsj hpj e, (hs.ports _).2 ⟨j, sj, { hbj with row := hsj, bound := hpj }, rfl⟩⟩
      case nodup => exact hs.nodup.erase p
      case apart =>
        intro i j si sj hi hj hsi hsj hpi hpj hij
        rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsi hsj
        by_cases ei : i = hd
        · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi; exact absurd rfl hpi
        · by_cases ej : j = hd
          · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right ei] at hsi; rw [ite_eq_right ej] at hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
      case heldPorts =>
        intro h hm
        rw [List.mem_filter] at hm
        obtain ⟨hm, hne⟩ := hm
        exact (List.mem_erase_of_ne (by simpa using hne)).2 (hs.heldPorts h hm)
      case' rows => refine ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
          exact hrowd _
        · rw [ite_eq_right e] at hsj
          have hr := hg j sj hj hsj
          refine { hr with handle := (by rw [hupj j e]; exact hr.handle), rx := ?_ }
          obtain ⟨es', met', pay', hrq''⟩ := hr.rx
          have hheld' := hrq''.held
          refine ⟨es', met', pay', { hrq'' with held := (fun hpj => ?_) }⟩
          show (q.host.held.filter (fun h => h.port != p)).filter
            (fun h => decide (h.port = portOfSock sj)) = _
          rw [← hheld' hpj, List.filter_filter]
          apply List.filter_congr
          intro h _
          have hne := hother j sj hj hsj hpj e
          by_cases ep : h.port = portOfSock sj
          · simp [ep, hne]
          · simp [ep]
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · rw [ite_eq_left e] at hsj; simp at hsj
        · rw [ite_eq_right e] at hsj
          obtain ⟨h1, h2⟩ := hgn j hj hsj
          exact ⟨h1, by rw [hupj j e]; exact h2⟩
      case' far => refine fun i hi => ?_
      · rw [hupj i (fun e => by rw [e] at hi; omega)]
        exact hs.far i hi
      case boot => exact boot_close hs.boot hd s0 s1 hro hrow' rfl hother (fun p' => by
                           show p' ∈ q.host.bootstrap.filter (fun q' => q' != p) ↔ _
                           simp [List.mem_filter, hpdef])

end UdpLayerSim
