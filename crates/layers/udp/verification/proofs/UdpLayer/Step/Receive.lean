import UdpLayer.Lemmas.Sim.Sockets
import UdpLayer.Effect.Call
import UdpLayer.Effect.SocketReceive
import UdpLayer.Inv.SendQueues
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.RangeMut
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Clause.TooSmall
import UdpLayer.Record.Build.Delivered
import UdpLayer.Record.Build.Held
import UdpLayer.Record.Build.IpAddrs
import UdpLayer.Record.Build.ReceivePort
import UdpLayer.Effect.MetaOptions
import UdpLayer.Effect.QueueFront
import UdpLayer.Effect.SocketReceivePort

/-! # Receive keeps `Sim`

`receive_sim`: any receive is `rfc/udp`'s receive rule (`received none` when
empty, `received (some h)` when the buffer fits, `receiveTooSmall needed` when
`out` is too short) and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

theorem front_none
    {q : Queue M P} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q [] met pay) : Queue.front refM mutM refP mutP q = ok none := by
  have h0 : q.len = 0#usize := UScalar.eq_of_val_eq (by rw [v.len]; rfl)
  exact (front_effect refM mutM refP mutP q none).mpr (.empty h0)

/-- `l` split at the first element passing `P`, `h`: `l` is `pre`, `h`,
`post`; nothing in `pre` passes `P`; `h` does; and `post` filters to `rest`. -/
structure FilterHead {α : Type} (P : α → Bool) (l : List α) (h : α) (rest pre post : List α) :
    Prop where
  /-- `l` is `pre`, `h`, `post`. -/
  split : l = pre ++ h :: post
  /-- Nothing in `pre` passes `P`. -/
  before : ∀ x ∈ pre, P x = false
  /-- `h` passes `P`. -/
  head : P h = true
  /-- `post` filters to `rest`. -/
  after : post.filter P = rest

/-- The first datagram held for `p`, taken out of the held list: what is
before it holds none for `p`. -/
theorem filter_head {α : Type} (P : α → Bool) :
    ∀ (l : List α) (h : α) (rest : List α), l.filter P = h :: rest →
      ∃ pre post, FilterHead P l h rest pre post
  | [], _, _, e => by simp at e
  | x :: xs, h, rest, e => by
    by_cases hx : P x = true
    · rw [List.filter_cons_of_pos hx, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact ⟨[], xs, { split := rfl, before := by simp, head := hx, after := e }⟩
    · rw [List.filter_cons_of_neg hx] at e
      obtain ⟨pre, post, hres⟩ := filter_head P xs h rest e
      obtain rfl := hres.split
      refine ⟨x :: pre, post, { hres with split := rfl, before := ?_ }⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simpa using hx
      · exact hres.before y hy

/-- Any receive operation (`admits := True`) is `rfc/udp`'s receive rule
(returning `received none` when empty, `received (some h)` when the buffer
fits, or `receiveTooSmall needed` when `out` is too short) and keeps `Sim`. -/
theorem receive_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x s' out', Returns (Udp.call mem s now (.Receive hd) out) (x, s', out')
      (∃ r host', HostAnswer mem c q.host (.receive (handlePort ups hd) (some out.length)) r host'
        (x, out') s' { q with host := host' } ups n ∧ SameSendQueues mem s.rows s'.rows) := by
  obtain ⟨o, back, hrowAt⟩ := hRows.law.agree s.rows hd
  have hro := hrowAt.row
  have hrm := hrowAt.row_mut
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hup : ∀ x out' j,
      handlePort (ups ++ [.answer (some (.Received hd x), out')]) j = handlePort ups j :=
    fun _ _ j => by rw [handlePort_append]
  have hupTS : ∀ needed out' j,
      handlePort (ups ++ [.answer (some (.ReceiveTooSmall hd needed), out')]) j = handlePort ups j :=
    fun _ _ j => by rw [handlePort_append]
  rcases o with _ | s0
  · have hback := hRows.none_back s.rows hd back hrm
    have hnull : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Received hd none), s, out,
        { returns := by rw [UdpEffect.call_receive_none now out hrm, hback],
          after := ⟨.received none, q.host,
            { step := ⟨q.host.held, ⟨fun h hm => by rw [hnull]; exact port_ne_zero hs (hs.heldPorts h hm), rfl⟩,
                rfl⟩,
              answer := rfl,
              sim := sim_ups hs (hup none out) }, SameSendQueues.refl hRows s.rows⟩ }⟩
  · have hn : hd.val < n.val := by
      by_cases h : hd.val < n.val
      · exact h
      · rw [hRows.past s.rows n hd hs.count (by omega)] at hro; simp at hro
    have h0 := hg hd s0 hn hro
    obtain ⟨es, met, pay, hrq⟩ := h0.rx
    have hv := hrq.view
    have hdg := hrq.datagrams
    have hes0 := hrq.unbound
    have hheld := hrq.held
    have hwrit0 := hRows.law.write s.rows hd s0 back hrm s0
    have hcnt := hwrit0.count
    have hrow0 := hwrit0.rows
    have hsame : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s0)) j = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j := by
      intro j; rw [hrow0]; by_cases e : j = hd <;> simp [e, hro]
    -- Writing `s0` back unchanged keeps `Sim`, whatever the call answered.
    have hkeep : ∀ a : An, (∀ j, handlePort (ups ++ [.answer a]) j = handlePort ups j) →
        Sim mem c { s with rows := back (some s0) } { q with host := q.host } (ups ++ [.answer a]) n := by
      intro a hupa
      refine sim_frame hs [.rows] [.handles] (by sim_same) (by sim_kept) ?_
      sim_rest
      case waits => exact hs.waits.write hRows hro hrm id
      case count => exact by rw [show ({ s with rows := back (some s0) } : Udp X M P R AD).rows =
                      back (some s0) from rfl, hcnt, hs.count]
      case slots => exact by rw [show ({ s with rows := back (some s0) } : Udp X M P R AD).rows = back (some s0) from rfl,
                            udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hro hrm, hs.slots]
      case ports => exact fun p => by rw [hs.ports p]; simp [BoundAt.rows_iff hsame]
      case apart => exact fun i j si sj hi hj hsi hsj => by
                      rw [hsame] at hsi hsj; exact hs.apart i j si sj hi hj hsi hsj
      case rows => exact ⟨g, fun j sj hj hsj => by rw [hsame] at hsj; exact row_congr (hg j sj hj hsj) rfl (hupa j),
                           fun j hj hsj => by rw [hsame] at hsj; rw [hupa]; exact hgn j hj hsj, hperm⟩
      case far => exact fun i hi => by rw [hupa]; exact hs.far i hi
      case boot => exact boot_same hs.boot rfl hsame
    cases es with
    | nil =>
      have hf := front_none mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
      have hrec : Socket.receive mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 hd out =
          ok (some (.Received hd none), s0, out) := by
        exact receive_empty _ _ _ _ hf
      have hcall : Udp.call mem s now
          (.Receive hd) out = ok (some (.Received hd none), { s with rows := back (some s0) }, out) :=
        UdpEffect.call_receive_some now hrm hrec
      have hnone : ∀ h ∈ q.host.held, h.port ≠ handlePort ups hd := by
        intro h hm
        rw [h0.handle]
        by_cases hp0 : s0.port = 0#u16
        · simp [hp0]; exact port_ne_zero hs (hs.heldPorts h hm)
        · simp only [hp0, ↓reduceIte]
          have hf0 := hheld hp0
          simp only [List.map_nil, List.filter_eq_nil_iff] at hf0
          intro ep; exact absurd (decide_eq_true ep) (hf0 h hm)
      refine ⟨_, _, _,
          { returns := hcall,
            after := ⟨.received none, q.host, { step := ⟨q.host.held, ⟨hnone, rfl⟩, rfl⟩, answer := rfl, sim := ?_ }, SameSendQueues.write hRows hro hrm rfl⟩ }⟩
      exact hkeep _ (hup none out)
    | cons m rest =>
      have hp0 : s0.port ≠ 0#u16 := fun e => by have := hes0 e; cases this
      have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
      have hpn : handlePort ups hd = portOfSock s0 := by rw [h0.handle]; simp [hp0]
      have hfil := hheld hp0
      rw [List.map_cons] at hfil
      obtain ⟨pre, post, hfh⟩ :=
        filter_head (fun h => decide (h.port = portOfSock s0)) q.host.held
          (heldOfEntry s0 pay.val m) (rest.map (heldOfEntry s0 pay.val)) hfil
      have hheldSplit := hfh.split
      have hpre := hfh.before
      have hhead := hfh.head
      have hpost := hfh.after
      have hheadp : (heldOfEntry s0 pay.val m).port = handlePort ups hd := by
        rw [hpn]; exact of_decide_eq_true hhead
      by_cases hmfit : m.len.val ≤ out.length
      · obtain ⟨hl, q', out2, hrs⟩ :=
          receive_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 hd out hv (hdg m List.mem_cons_self) hmfit
        have hrec := hrs.receive
        have hv' := hrs.view
        have hheldEq := hrs.held
        have hcall : Udp.call mem s now
            (.Receive hd) out =
            ok (some (.Received hd (some hl)), { s with rows := back (some { s0 with rx := q' }) },
              out2) :=
          UdpEffect.call_receive_some now hrm hrec
        set s1 : Socket M P := { s0 with rx := q' } with hs1def
        have hwrit := hRows.law.write s.rows hd s0 back hrm s1
        have hcnt := hwrit.count
        have hrow' := hwrit.rows
        have hother : ∀ j sj, j.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
            j ≠ hd → portOfSock sj ≠ portOfSock s0 := by
          intro j sj hj hsj hpj e he
          exact hs.apart j hd sj s0 hj hn hsj hro hpj hp0 e (by rw [he]; exact overlaps_refl _)
        refine ⟨_, _, _,
            { returns := hcall,
              after := ⟨.received (some (heldOf hl out2.val)), { q.host with held := pre ++ post },
                { step := ⟨pre ++ post, UdpClause.taken_iff.mpr ⟨pre, post,
                    { split := by rw [hheldEq]; exact hheldSplit, port := by rw [hheldEq]; exact hheadp,
                      rest := rfl }⟩, rfl⟩,
                  answer := rfl,
                  sim := ?_ }, SameSendQueues.write hRows hro hrm rfl⟩ }⟩
        refine sim_frame hs [.rows] [.held, .handles] (by sim_same) (by sim_kept) ?_
        sim_rest
        case waits => exact hs.waits.write hRows hro hrm id
        case count => exact by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows =
                        back (some s1) from rfl, hcnt, hs.count]
        case slots => exact by rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1) from rfl,
                              udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hro hrm, hs.slots]
        case ports =>
          intro p
          rw [hs.ports p]
          constructor
          · rintro ⟨j, sj, hbj, rfl⟩
            have hsj := hbj.row
            by_cases e : j = hd
            · subst e
              rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              exact ⟨j, s1, { lt := hn, row := (by rw [hrow']; simp), bound := hp0 }, rfl⟩
            · exact ⟨j, sj, { hbj with row := (by rw [hrow', ite_eq_right e]; exact hsj) }, rfl⟩
          · rintro ⟨j, sj, hbj, rfl⟩
            have hj := hbj.lt
            have hsj := hbj.row
            have hpj := hbj.bound
            rw [hrow'] at hsj
            by_cases e : j = hd
            · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              exact ⟨j, s0, { lt := hn, row := hro, bound := hp0 }, rfl⟩
            · rw [ite_eq_right e] at hsj
              exact ⟨j, sj, { hbj with row := hsj }, rfl⟩
        case apart =>
          intro i j si sj hi hj hsi hsj hpi hpj hij
          rw [hrow'] at hsi hsj
          by_cases ei : i = hd
          · subst ei; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
            rw [ite_eq_right (Ne.symm hij)] at hsj
            exact hs.apart i j s0 sj hi hj hro hsj hp0 hpj hij
          · rw [ite_eq_right ei] at hsi
            by_cases ej : j = hd
            · subst ej; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              exact hs.apart i j si s0 hi hj hsi hro hpi hp0 hij
            · rw [ite_eq_right ej] at hsj
              exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
        case heldPorts =>
          intro h hm
          apply hs.heldPorts h
          rw [hheldSplit]
          rcases List.mem_append.1 hm with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        case rows =>
          refine ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩
          · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1) from rfl,
              hrow'] at hsj
            by_cases e : j = hd
            · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              refine { h0 with
                       handle := (by rw [hup]; exact h0.handle),
                       rx := ⟨rest, met, pay, { hrq with view := hv', datagrams := (fun m' hm' => hdg m' (List.mem_cons_of_mem _ hm')), unbound := (fun h => absurd h hp0), held := (fun _ => ?_) }⟩ }
              show (pre ++ post).filter (fun h => decide (h.port = portOfSock s0)) =
                rest.map (heldOfEntry s0 pay.val)
              rw [List.filter_append, List.filter_eq_nil_iff.2 (fun x hx => by
                simp [hpre x hx]), List.nil_append, hpost]
            · rw [ite_eq_right e] at hsj
              have hr := hg j sj hj hsj
              refine { hr with handle := (by rw [hup]; exact hr.handle), rx := ?_ }
              obtain ⟨es', met', pay', hrq''⟩ := hr.rx
              have hheld' := hrq''.held
              refine ⟨es', met', pay', { hrq'' with held := (fun hpj => ?_) }⟩
              show (pre ++ post).filter (fun h => decide (h.port = portOfSock sj)) = _
              have h1 := hheld' hpj
              rw [hheldSplit, List.filter_append, List.filter_cons_of_neg (by
                have hne := hother j sj hj hsj hpj e
                show ¬ (decide ((heldOfEntry s0 pay.val m).port = portOfSock sj) = true)
                simp [heldOfEntry, Ne.symm hne]), ← List.filter_append] at h1
              exact h1
          · rw [show ({ s with rows := back (some s1) } : Udp X M P R AD).rows = back (some s1) from rfl,
              hrow'] at hsj
            by_cases e : j = hd
            · rw [ite_eq_left e] at hsj; simp at hsj
            · rw [ite_eq_right e] at hsj
              obtain ⟨h1, h2⟩ := hgn j hj hsj
              exact ⟨h1, by rw [hup]; exact h2⟩
        case far =>
          intro i hi
          rw [hup]; exact hs.far i hi
        case boot => exact boot_replace hs.boot rfl hd s0 s1 hro hrow' rfl rfl rfl rfl
      · -- Buffer too small: `Socket.receive` returns `ReceiveTooSmall hd m.len` without mutating queues.
        have hnotle : ¬ m.len.val ≤ out.val.length := by show ¬ m.len.val ≤ out.length; omega
        have hrec : Socket.receive mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 hd out =
            ok (some (.ReceiveTooSmall hd m.len), s0, out) := by
          exact receive_short _ _ _ _ hfr (by omega)
        have hcall : Udp.call mem s now
            (.Receive hd) out = ok (some (.ReceiveTooSmall hd m.len), { s with rows := back (some s0) }, out) :=
          UdpEffect.call_receive_some now hrm hrec
        obtain ⟨sp, ch, k, hdk⟩ := hdg m List.mem_cons_self
        have hent := hdk.entry
        have hkle := hdk.options_le
        have hb : m.offset.val + m.len.val ≤ pay.length :=
          UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
        have hoctlen : (octetsOf pay.val m).length = m.len.val := by
          simp only [octetsOf, List.length_take, List.length_drop]
          have : m.offset.val + m.len.val ≤ pay.val.length := hb; omega
        have hneed : m.len.val = (heldOfEntry s0 pay.val m).datagram.data.length +
            (heldOfEntry s0 pay.val m).options.length := by
          simp only [heldOfEntry, optLen, hent, octs_length, List.length_take, List.length_drop, hoctlen]
          omega
        refine ⟨_, _, _,
            { returns := hcall,
              after := ⟨.receiveTooSmall m.len.val, q.host,
                { step := ⟨UdpClause.tooSmall_iff.2 ⟨heldOfEntry s0 pay.val m,
                    { mem := (by rw [hheldSplit]; simp), port := hheadp, needed_eq := hneed, short := (by omega) }⟩, rfl⟩,
                  answer := rfl,
                  sim := ?_ }, SameSendQueues.write hRows hro hrm rfl⟩ }⟩
        exact hkeep _ (hupTS _ out)

end UdpLayerSim
