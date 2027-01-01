import UdpLayer.Inv.SocketWaits
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Sim.Sockets
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Inv.Sim.Ports
import UdpLayer.Effect.BindAt

/-! # Binding a free row keeps `Sim`

`bind_row_sim`: `Udp::bind_row` on an unbound socket, for a port no bound
socket overlaps, adds that receive port to the host's and keeps `Sim`. The row
is any unbound one. `BindQueues` is what a bind leaves of the send queues. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A bind leaves the rows, or writes one: the new row's send queue stands for
the same sends, waiting for the same lookups. -/
def BindQueues (c : Cfg) (s next : Udp X M P R AD) (q : Udp.Host.Run)
    (history : List Up') (n : Usize)
    (g : Nat → List Udp.Host.Taken) : Prop :=
  next.rows = s.rows ∨
  ∃ i old new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧
    (∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j =
      if j = i then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j) ∧
    (∀ packets, SocketWaits mem old.tx packets → SocketWaits mem new.tx packets) ∧
    RowsWithSends mem c next q history n g

/-- Shared `Sim` preservation when binding a non-clashing nonzero port into free row `F`. -/
theorem sim_bind_free
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n F : Usize} {s0 : Socket M P} {back : Option (Socket M P) → R}
    (hs : Sim mem c s q ups n)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    (chosen : fictionet_interface_datagrams_with_ports.BindRequest)
    (out : Slice U8) (h0 : chosen.port ≠ 0#u16)
    (hFn : F.val < n.val) (hs0 : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows F = ok (some s0)) (unbound : Unbound mem s0)
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows F = ok (some s0, back))
    (hnc : ∀ j : Usize, j.val < n.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows chosen j)
    (eb' : U64) (qeb' : Nat) (heb : eb'.val = qeb' % 2 ^ 64)
    (s1 : Socket M P) (h1p : s1.port = chosen.port) (h1a : s1.address = chosen.address)
    (h1r : s1.remote = chosen.remote) (h1rx : s1.rx = s0.rx) (h1b : s1.bootstrap = .Off)
    (waiting : s1.waiting = s0.waiting)
    (sizes : SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst s0.tx s1.tx)
    (waits : ∀ packets, SocketWaits mem s0.tx packets → SocketWaits mem s1.tx packets)
    (h1tx : ∀ g : List Udp.Host.Taken,
      (∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c s0.tx g es met pay) →
      ∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c s1.tx g es met pay) :
    let p := (bindOf chosen).receivePort
    p ∉ q.host.ports ∧
    Sim mem c
      ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD)
      { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb', sockets := q.sockets.bind F.val p }
      (ups ++ [.answer (some (.Bound (.Bound (UdpBuild.receivePort chosen.port (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) n
    ∧ BindQueues mem c s
      { s with rows := back (some s1), ephemeral_binds := eb' }
      { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb', sockets := q.sockets.bind F.val p }
      (ups ++ [.answer (some (.Bound (.Bound (UdpBuild.receivePort chosen.port
        (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) n g := by
  dsimp only
  set p := (bindOf chosen).receivePort with hpdef
  have hp1 : portOfSock s1 = p := by
    simp only [portOfSock, h1p, h1a, h1r, hpdef, bindOf, Udp.Host.BindRequest.receivePort]
  have hs1p : s1.port = chosen.port := h1p
  have hwrit := hRows.law.write s.rows F s0 back hrm s1
  have hcnt := hwrit.count
  have hrows := hwrit.rows
  have hp0 := unbound.port
  have hold : ∀ j : Usize, j.val < n.val → ∀ sj, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) →
      sj.port ≠ 0#u16 → j ≠ F := by
    intro j _ sj hsj hpj e
    subst e
    rw [hs0, Result.ok.injEq, Option.some.injEq] at hsj
    subst hsj
    exact hpj hp0
  have hnotin : p ∉ q.host.ports := by
    intro hin
    obtain ⟨j, sj, hbj, he⟩ := (hs.ports p).1 hin
    have hj := hbj.lt
    have hsj := hbj.row
    have hpj := hbj.bound
    exact hnc j hj ⟨sj, hsj, hpj, by rw [← he]; exact overlaps_refl p⟩
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) j =
      if j = F then ok (some s1) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j := hrows
  obtain ⟨hg, hgn, hperm⟩ := rowView
  have hupF : handlePort (ups ++ [.answer (some (.Bound (.Bound
      (UdpBuild.receivePort chosen.port (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) F = p := by
    rw [handlePort_append]; simp only [↓reduceIte]; rfl
  have hupj : ∀ j, j ≠ F → handlePort (ups ++ [.answer (some (.Bound (.Bound
      (UdpBuild.receivePort chosen.port (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) j =
      handlePort ups j := by
    intro j hj; rw [handlePort_append]; simp only [show F ≠ j from fun e => hj e.symm, ↓reduceIte]
  have nextRows : RowsWithSends mem c
      { s with rows := back (some s1), ephemeral_binds := eb' }
      { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb', sockets := q.sockets.bind F.val p }
      (ups ++ [.answer (some (.Bound (.Bound (UdpBuild.receivePort chosen.port
        (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) n g := by
    refine ⟨(fun j sj hj hsj => ?_), (fun j hj hsj => ?_), hperm⟩
    · show Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb', sockets := q.sockets.bind F.val p } _ j sj (g j.val)
      rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows = back (some s1) from rfl,
        hrow'] at hsj
      by_cases e : j = F
      · subst e
        rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj
        have h0' := hg j s0 hFn hs0
        refine { handle := (by rw [hupF, hs1p]; simp [h0, hp1]), rx := ?_, tx := h1tx _ h0'.tx, slot := h0'.slot }
        obtain ⟨es, met, pay, hrq⟩ := h0'.rx
        have hv := hrq.view
        have hes0 := hrq.unbound
        rw [← h1rx] at hv
        refine ⟨es, met, pay, { hrq with view := hv, unbound := (fun e => absurd e (by rw [hs1p]; exact h0)), held := (fun _ => ?_) }⟩
        rw [hes0 hp0, List.map_nil]
        show q.host.held.filter (fun h => decide (h.port = portOfSock s1)) = []
        rw [List.filter_eq_nil_iff]
        intro h hm e
        have := hs.heldPorts h hm
        rw [of_decide_eq_true e, hp1] at this
        exact hnotin this
      · rw [ite_eq_right e] at hsj
        exact row_congr (hg j sj hj hsj) rfl (hupj j e)
    · rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows = back (some s1) from rfl,
        hrow'] at hsj
      by_cases e : j = F
      · rw [ite_eq_left e] at hsj; simp at hsj
      · rw [ite_eq_right e] at hsj
        obtain ⟨h1, h2⟩ := hgn j hj hsj
        exact ⟨h1, by rw [hupj j e]; exact h2⟩
  refine ⟨hnotin, ?_, Or.inr ⟨F, s0, s1, hs0, hrows, waits, nextRows⟩⟩
  refine sim_frame hs [.rows, .ephemeralBinds] [.ports, .ephemeralBinds, .handles, .sockets] (by sim_same) (by sim_kept) ?_
  sim_rest
  case ephemeral => exact ⟨hs.ephemeral.1, heb⟩
  case count => exact by rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows =
                        back (some s1) from rfl, hcnt, hs.count]
  case sockets =>
    refine hs.sockets.replaced hs0 hrows fun {held} is => ?_
    have memory_ : held.octets ≠ 0 := (of_decide_eq_true (Library.ok_inj ((is.unbound _ _).symm.trans unbound))).2
    exact { rx := h1rx ▸ is.rx, tx := is.tx.same_ sizes, least := is.least, bound := fun _ => memory_
            port := by rw [hs1p, ite_eq_right h0, hp1] }
  case ports =>
    intro p'
    show p' ∈ p :: q.host.ports ↔ _
    rw [List.mem_cons]
    constructor
    · rintro (rfl | hin)
      · exact ⟨F, s1, { lt := hFn, row := (by rw [hrow']; simp), bound := (by rw [hs1p]; exact h0) }, hp1.symm⟩
      · obtain ⟨j, sj, hbj, rfl⟩ := (hs.ports p').1 hin
        have hj := hbj.lt
        have hsj := hbj.row
        have hpj := hbj.bound
        refine ⟨j, sj, { hbj with row := ?_ }, rfl⟩
        rw [hrow', ite_eq_right (hold j hj sj hsj hpj)]; exact hsj
    · rintro ⟨j, sj, hbj, rfl⟩
      have hj := hbj.lt
      have hsj := hbj.row
      have hpj := hbj.bound
      rw [hrow'] at hsj
      by_cases e : j = F
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; exact Or.inl hp1
      · rw [ite_eq_right e] at hsj
        exact Or.inr ((hs.ports _).2 ⟨j, sj, { hbj with row := hsj }, rfl⟩)
  case nodup => exact List.nodup_cons.2 ⟨hnotin, hs.nodup⟩
  case apart =>
    intro i j si sj hi hj hsi hsj hpi hpj hij
    show ¬ (portOfSock si).Overlaps (portOfSock sj)
    rw [hrow'] at hsi hsj
    by_cases ei : i = F
    · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi
      subst hsi
      have ej : j ≠ F := fun e => hij (by rw [ei, e])
      rw [ite_eq_right ej] at hsj
      intro ho
      rw [hp1] at ho
      exact hnc j hj ⟨sj, hsj, hpj, overlaps_symm ho⟩
    · rw [ite_eq_right ei] at hsi
      by_cases ej : j = F
      · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj
        exact fun ho => hnc i hi ⟨si, hsi, hpi, by rw [hp1] at ho; exact ho⟩
      · rw [ite_eq_right ej] at hsj
        exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
  case heldPorts => exact fun h hh' => List.mem_cons_of_mem _ (hs.heldPorts h hh')
  case rows => exact Exists.intro g nextRows
  case waits => exact hs.waits.write hRows hs0 hrm fun none_ => waiting.trans none_
  case far =>
    intro i hi
    have e : i ≠ F := fun e => by rw [e] at hi; omega
    rw [hupj i e]
    exact hs.far i hi
  case boot =>
    rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows =
      back (some s1) from rfl]
    refine { mode := hs.boot.mode, ports := fun p' => ?_, acquiring := fun j sj hj hsj hb => ?_ }
    · show p' ∈ q.host.bootstrap ↔ _
      rw [hs.boot.ports p']
      constructor
      · rintro ⟨j, sj, hbat', rfl⟩
        have hj := hbat'.lt
        have hsj := hbat'.row
        have hpj := hbat'.bound
        refine ⟨j, sj, { hbat' with row := ?_ }, rfl⟩
        rw [hrow', ite_eq_right (hold j hj sj hsj hpj)]; exact hsj
      · rintro ⟨j, sj, hbat, rfl⟩
        have hj := hbat.lt
        have hsj := hbat.row
        have hb := hbat.acquiring
        rw [hrow'] at hsj
        by_cases e : j = F
        · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
          subst hsj; rw [h1b] at hb; cases hb
        · rw [ite_eq_right e] at hsj; exact ⟨j, sj, { hbat with row := hsj, acquiring := hb }, rfl⟩
    · rw [hrow'] at hsj
      by_cases e : j = F
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; rw [h1b] at hb; cases hb
      · rw [ite_eq_right e] at hsj; exact hs.boot.acquiring j sj hj hsj hb

/-- `bind_row` on the unbound socket at `F`, for a port no bound socket
overlaps: the receive port is the host's new one, and `Sim` is kept. -/
theorem bind_row_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    {g : Nat → List Udp.Host.Taken} (rowView : RowsWithSends mem c s q ups n g)
    (chosen : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8)
    (named : chosen.port ≠ 0#u16) {F : Usize}
    (free : Free mem s.rows F)
    (apart : ∀ j : Usize, j.val < n.val →
      ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows chosen j) :
    let p := (bindOf chosen).receivePort
    let native := UdpBuild.receivePort chosen.port (address := chosen.address) (remote := chosen.remote)
    let q' : Udp.Host.Run := { q with host := { q.host with ports := p :: q.host.ports }, sockets := q.sockets.bind F.val p }
    let ups' := ups ++ [.answer (some (.Bound (.Bound native) (some F)), out)]
    ∃ s', Returns (Udp.bind_row mem s F chosen) (.Bound native, s')
      (p ∉ q.host.ports ∧ Sim mem c s' q' ups' n ∧ BindQueues mem c s s' q' ups' n g) := by
  dsimp only
  obtain ⟨s0, hs0, unbound⟩ := free
  have hFn : F.val < n.val := by
    by_contra h
    have := hRows.past s.rows n F hs.count (by omega)
    rw [hs0] at this
    cases Library.ok_inj this
  obtain ⟨o, back, hrowAt⟩ := hRows.law.agree s.rows F
  have hro := hrowAt.row
  have hrm := hrowAt.row_mut
  rw [hs0, Result.ok.injEq] at hro; subst hro
  have hsb := socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 chosen named
  have checked := fun (sent : List Udp.Host.Taken) htx =>
    check_source_row (c := c) (g := sent) mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
      hs.config.cfg_ok { s0 with
        port := chosen.port
        address := chosen.address
        checked4 := SourceCheck.Unchecked
        checked6 := SourceCheck.Unchecked
        remote := chosen.remote
        bootstrap := Bootstrap.Off } htx mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
  obtain ⟨s2, hck, hcs2⟩ := checked _ (rowView.1 F s0 hFn hs0).tx
  obtain ⟨fresh, sim, sends⟩ := sim_bind_free mem hRows hs rowView chosen out named hFn hs0 unbound hrm
    apart s.ephemeral_binds q.ephemeralBinds hs.ephemeral.2 s2 hcs2.port hcs2.address hcs2.remote
    hcs2.rx hcs2.bootstrap hcs2.waiting hcs2.sizes (fun _ held => held.congr hcs2.waits rfl) (fun sent htx => by
      obtain ⟨s3, hck3, hcs3⟩ := checked sent htx
      rw [hck, Result.ok.injEq] at hck3
      subst hck3
      exact hcs3.tx)
  exact ⟨{ s with rows := back (some s2) },
    { returns := (bind_row_effect mem _ _ _ _ _).mpr (.wrote hrm hsb hck)
      after := ⟨fresh, sim, sends⟩ }⟩

end UdpLayerSim
