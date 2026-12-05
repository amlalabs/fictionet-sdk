import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Lemmas.Memory

/-! # Send: the source and the queue

`choose_source_spec` states `Udp::choose_source`; `queue_anywhere_loop_spec`:
the loop pushes the send onto the first row with room, or changes no row. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem perm_flatMap_set {α : Type} (g : Nat → List α) (n k : Nat) (x : α) (hk : k < n) :
    ((List.range n).flatMap (fun i => if i = k then g i ++ [x] else g i)).Perm
      ((List.range n).flatMap g ++ [x]) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton]
    by_cases e : k = m
    · subst e
      have hpre : (List.range k).flatMap (fun i => if i = k then g i ++ [x] else g i) =
          (List.range k).flatMap g := by
        apply List.flatMap_congr
        intro i hi
        rw [List.mem_range] at hi
        simp [show i ≠ k by omega]
      rw [hpre]
      simp [List.append_assoc]
    · have hlt : k < m := by omega
      have hne : m ≠ k := fun h => e h.symm
      simp only [hne, ↓reduceIte]
      have h1 := (ih hlt).append_right (g m)
      have h2 : List.Perm (((List.range m).flatMap g ++ [x]) ++ g m)
          (((List.range m).flatMap g ++ g m) ++ [x]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ (List.perm_append_comm)
      exact h1.trans h2

/-- `queue_anywhere_loop` pushes the send onto the first row with room and returns `true`,
or returns `false` leaving every row unchanged when every populated row's send
queue either already holds an entry or has payload buffer shorter than `data`. -/
theorem queue_anywhere_loop_spec
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (dst loc : fictionet_core.addresses.Address) (dport : U16) (e : Entry)
    (data : Slice U8) (n : Usize) :
    ∀ (k : Nat) (at' : Usize) (t : R), n.val - at'.val = k → at'.val ≤ n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok n →
      (∀ i s, at'.val ≤ i.val → i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s) →
        ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst s.tx es met pay ∧ pay.length + data.length ≤ Usize.max) →
      ∃ t' b, Udp.queue_anywhere_loop mem
          t loc dst dport e data n at' = ok (b, t') ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t' = ok n ∧
        match b with
        | true =>
          ∃ j s0 q', at'.val ≤ j.val ∧ j.val < n.val ∧
            mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s0) ∧
            Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0.tx loc dst dport e data =
              ok (true, q') ∧
            (∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = if i = j then ok (some { s0 with tx := q' }) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i)
        | false =>
          (∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i) ∧
          (∀ i s, at'.val ≤ i.val → i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s) →
            ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst s.tx es met pay ∧ (es ≠ [] ∨ pay.length < data.length)) := by
  intro k
  induction k with
  | zero =>
    intro at' t hk hle hcnt _
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨t, false, by rw [Udp.queue_anywhere_loop]; simp [hlt], hcnt, fun _ => rfl,
      fun i _ hi1 hi2 _ => by omega⟩
  | succ k ih =>
    intro at' t hk hle hcnt hviews
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 t at'
    rcases o with _ | s0
    · have hback := hRows.2.2 t at' back hrm
      obtain ⟨t', b, hloop, hcnt', hbm⟩ :=
        ih at1 t (by omega) (by omega) hcnt
          (fun i s hi1 hi2 hs => hviews i s (by omega) hi2 hs)
      refine ⟨t', b, by rw [Udp.queue_anywhere_loop]; simp [hlt, hrm, hat1, hback, hloop], hcnt', ?_⟩
      cases b with
      | true =>
        obtain ⟨j', s0', q', hj'1, hj'2, hj'r, hj'p, hrows'⟩ := hbm
        exact ⟨j', s0', q', by omega, hj'2, hj'r, hj'p, hrows'⟩
      | false =>
        obtain ⟨hsame', hfull'⟩ := hbm
        refine ⟨hsame', fun i s hi1 hi2 hs => ?_⟩
        by_cases e : i = at'
        · subst e; rw [hro] at hs; simp at hs
        · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          exact hfull' i s (by omega) hi2 hs
    · obtain ⟨es, met, pay, hv, hover⟩ := hviews at' s0 (le_refl _) hltv hro
      obtain ⟨b, q', hpush, hfalse, htrue⟩ :=
        push_tx_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hP hv loc dst dport e data hover
      cases b
      · obtain ⟨rfl, hfull0⟩ := hfalse rfl
        obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 t at' s0 back hrm s0
        have hsame : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s0)) i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i := by
          intro i; rw [hrow1]; by_cases e : i = at' <;> simp [e, hro]
        obtain ⟨t', b', hloop, hcnt', hbm⟩ :=
          ih at1 (back (some s0)) (by omega) (by omega) (by rw [hcnt1, hcnt])
            (fun i s hi1 hi2 hs => by rw [hsame] at hs; exact hviews i s (by omega) hi2 hs)
        refine ⟨t', b', by rw [Udp.queue_anywhere_loop]; simp [hlt, hrm, hpush, hat1, hloop], hcnt', ?_⟩
        cases b' with
        | true =>
          obtain ⟨j', s0', q'', hj'1, hj'2, hj'r, hj'p, hrows'⟩ := hbm
          exact ⟨j', s0', q'', by omega, hj'2, by rw [← hsame]; exact hj'r, hj'p,
            fun i => by rw [hrows', hsame]⟩
        | false =>
          obtain ⟨hsame', hfull'⟩ := hbm
          refine ⟨fun i => by rw [hsame', hsame], fun i s hi1 hi2 hs => ?_⟩
          by_cases e : i = at'
          · subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
            exact ⟨es, met, pay, hv, hfull0⟩
          · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
            exact hfull' i s (by omega) hi2 (by rw [hsame]; exact hs)
      · obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 t at' s0 back hrm { s0 with tx := q' }
        refine ⟨back (some { s0 with tx := q' }), true, by rw [Udp.queue_anywhere_loop]; simp [hlt, hrm, hpush],
          by rw [hcnt1, hcnt], at', s0, q', le_refl _, hltv, hro, hpush, hrow1⟩

theorem u32_zero_to_be_bytes :
    octs (core.num.U32.to_be_bytes 0#u32).val = [0, 0, 0, 0] := by
  have h : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
    rw [CodecMeaning.u32_to_be_bytes]; decide
  simp [h]

private theorem u32_max_to_be_bytes :
    octs (core.num.U32.to_be_bytes core.num.U32.MAX).val = [255, 255, 255, 255] := by
  have h : (core.num.U32.to_be_bytes core.num.U32.MAX).val = [255#u8, 255#u8, 255#u8, 255#u8] := by
    rw [CodecMeaning.u32_to_be_bytes]; decide
  simp [h]

theorem v4_eq_zero_iff (a : Std.Array U8 4#usize) :
    core.num.U32.from_be_bytes a = 0#u32 ↔ toAddress (.V4 a) = .v4 [0, 0, 0, 0] rfl := by
  constructor
  · intro h
    have ha : a = core.num.U32.to_be_bytes 0#u32 := by rw [← h, to_from_u32]
    subst ha
    simp only [toAddress, Udp.Host.Address.v4.injEq]
    exact u32_zero_to_be_bytes
  · intro h
    simp only [toAddress, Udp.Host.Address.v4.injEq] at h
    have ha : a = core.num.U32.to_be_bytes 0#u32 := by
      apply Std.Array.ext
      apply octs_inj
      rw [h, u32_zero_to_be_bytes]
    rw [ha, from_to_u32]

private theorem v4_eq_bcast_iff (a : Std.Array U8 4#usize) :
    core.num.U32.from_be_bytes a = core.num.U32.MAX ↔
      toAddress (.V4 a) = .v4 [255, 255, 255, 255] rfl := by
  constructor
  · intro h
    have ha : a = core.num.U32.to_be_bytes core.num.U32.MAX := by rw [← h, to_from_u32]
    subst ha
    simp only [toAddress, Udp.Host.Address.v4.injEq]
    exact u32_max_to_be_bytes
  · intro h
    simp only [toAddress, Udp.Host.Address.v4.injEq] at h
    have ha : a = core.num.U32.to_be_bytes core.num.U32.MAX := by
      apply Std.Array.ext
      apply octs_inj
      rw [h, u32_max_to_be_bytes]
    rw [ha, from_to_u32]

theorem choose_source_spec
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD}
    (hs4 : s.source4 = c.s4) (hs6 : s.source6 = c.s6) (hA : mem.coreconvertAsRefSelf_AddressesAddressesInst.as_ref s.addresses = ok c.addrs)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
    (st : Udp.Host.State) (busy : Bool)
    (hnb : ∀ a, req.source = some a →
      Udp.Host.InitializationSend (sendFactsOf c st.ports st.bootstrap (sendOf req)) (toAddress a)
        (toAddress req.destination) = false) :
    ∃ r, Udp.choose_source mem s
        req.source req.destination = ok r ∧
      match r with
      | .Ok loc =>
          Udp.Host.sendSource (sendFactsOf c st.ports st.bootstrap (sendOf req)) (sendOf req) =
            some (toAddress loc) ∧
          (source_ok loc req.destination c.s4 c.s6 = ok true ∨
            OtherAddr c.addrs loc req.destination) ∧
          resolved loc c.s4 c.s6 = ok loc
      | .Err why =>
          Udp.Host.RefusalAllowed
            { sendFactsOf c st.ports st.bootstrap (sendOf req) with sendQueueBusy := busy }
            (sendOf req) (udpSendRefusalOf why) := by
  cases hsrc : req.source with
  | none =>
    cases hdst : req.destination with
    | V4 d =>
      obtain ⟨g, hg, -⟩ := group4_spec c.s4
      by_cases hc4 : c.s4 = 0#u32
      · refine ⟨.Err .NoSourceAddress,
          by unfold Udp.choose_source; rw [hs4, hg]; simp [hc4], ?_⟩
        exact ⟨by simp [sendOf, hsrc], by simp [sendFactsOf, sendOf, hdst, toAddress,
          Udp.Host.Address.isV4, hc4]⟩
      · have hg0 := hcfg.2.1 hc4
        refine ⟨.Ok (.V4 (core.num.U32.to_be_bytes c.s4)),
          by unfold Udp.choose_source fictionet_core.addresses.Address.v4; simp [hs4, hg0, hc4, lift],
          ?_, ?_, ?_⟩
        · simp [Udp.Host.sendSource, sendFactsOf, sendOf, hsrc, hdst, toAddress,
            Udp.Host.Address.isV4, hc4]
        · unfold source_ok; simp [hg0, hc4, lift, from_to_u32]
        · unfold resolved; simp [hc4, lift, from_to_u32]
    | V6 d =>
      obtain ⟨g, hg, -⟩ := group6_spec c.s6
      by_cases hc6 : c.s6 = 0#u128
      · refine ⟨.Err .NoSourceAddress,
          by unfold Udp.choose_source; rw [hs6, hg]; simp [hc6], ?_⟩
        exact ⟨by simp [sendOf, hsrc], by simp [sendFactsOf, sendOf, hdst, toAddress,
          Udp.Host.Address.isV4, hc6]⟩
      · have hg0 := hcfg.2.2.1 hc6
        refine ⟨.Ok (.V6 (core.num.U128.to_be_bytes c.s6)),
          by unfold Udp.choose_source fictionet_core.addresses.Address.v6; simp [hs6, hg0, hc6, lift],
          ?_, ?_, ?_⟩
        · simp [Udp.Host.sendSource, sendFactsOf, sendOf, hsrc, hdst, toAddress,
            Udp.Host.Address.isV4, hc6]
        · unfold source_ok; simp [hg0, hc6, lift, from_to_u128]
        · unfold resolved; simp [hc6, lift, from_to_u128]
  | some a =>
    obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) mem hcfg hs4 hs6 hA a
    cases bown
    · refine ⟨.Err .SourceNotLocal, by unfold Udp.choose_source; simp [hown], ?_⟩
      refine ⟨toAddress a, by simp [sendOf, hsrc], ?_⟩
      rintro (⟨hmem, -⟩ | hinit)
      · have := hownv.2 hmem; cases this
      · have h2 : Udp.Host.InitializationSend
            { sendFactsOf c st.ports st.bootstrap (sendOf req) with sendQueueBusy := busy }
            (toAddress a) (sendOf req).destination = false := hnb a hsrc
        rw [h2] at hinit; cases hinit
    · have hmem : toAddress a ∈ hostAddressesOf c := hownv.1 rfl
      have hsf := same_family_spec a req.destination
      cases hsfv : (toAddress a).sameFamily (toAddress req.destination)
      · rw [hsfv] at hsf
        refine ⟨.Err .FamilyMismatch, by unfold Udp.choose_source; simp [hown, hsf], ?_⟩
        exact ⟨toAddress a, by simp [Udp.Host.sendSource, sendOf, hsrc], hsfv⟩
      · rw [hsfv] at hsf
        refine ⟨.Ok a, by unfold Udp.choose_source; simp [hown, hsf],
          by simp [Udp.Host.sendSource, sendOf, hsrc], ?_, ?_⟩
        · cases a with
          | V4 o =>
            cases hdst : req.destination with
            | V6 _ => simp [toAddress, Udp.Host.Address.sameFamily, Udp.Host.Address.isV4, hdst] at hsfv
            | V4 _ =>
              rcases (mem_hostAddressesOf_v4 c o).1 hmem with ⟨hc4, hu⟩ | hoth
              · left
                have hg0 := hcfg.2.1 hc4
                unfold source_ok; simp [hg0, hc4, lift, hu]
              · right; exact hoth
          | V6 o =>
            cases hdst : req.destination with
            | V4 _ => simp [toAddress, Udp.Host.Address.sameFamily, Udp.Host.Address.isV4, hdst] at hsfv
            | V6 _ =>
              rcases (mem_hostAddressesOf_v6 c o).1 hmem with ⟨hc6, hu⟩ | hoth
              · left
                have hg0 := hcfg.2.2.1 hc6
                unfold source_ok; simp [hg0, hc6, lift, hu]
              · right; exact hoth
        · cases a with
          | V4 o =>
            have h0 : core.num.U32.from_be_bytes o ≠ 0#u32 := by
              rcases (mem_hostAddressesOf_v4 c o).1 hmem with ⟨hc4, hu⟩ | ⟨h0, -⟩
              · rw [hu]; exact hc4
              · exact h0
            unfold resolved; simp [h0, lift]
          | V6 o =>
            have h0 : core.num.U128.from_be_bytes o ≠ 0#u128 := by
              rcases (mem_hostAddressesOf_v6 c o).1 hmem with ⟨hc6, hu⟩ | ⟨h0, -⟩
              · rw [hu]; exact hc6
              · exact h0
            unfold resolved; simp [h0, lift]

/-- A source `sendable` accepts (the interface's, `source_ok`, or another of
the host's addresses, `OtherAddr`), as `resolved` leaves it: of the remote's
family, one of the host's addresses, not a group address, not zero. -/
theorem src_facts {c : Cfg} (hcfg : CfgOk c)
    {loc dst : fictionet_core.addresses.Address}
    (hsrc : source_ok loc dst c.s4 c.s6 = ok true ∨ OtherAddr c.addrs loc dst)
    (hres : resolved loc c.s4 c.s6 = ok loc) :
    ∃ A, SameIp loc dst A ∧ toAddress loc ∈ hostAddressesOf c ∧
      (toAddress loc).groupAddress = false ∧ (toAddress loc).zero = false := by
  rcases hsrc with hsok | hoth
  · obtain ⟨⟨A, hA⟩, hnum, hgrp, hzero⟩ := source_facts loc dst c.s4 c.s6 hsok loc hres
    refine ⟨A, hA, ?_, hgrp, hzero⟩
    cases hml : loc with
    | V4 u =>
      rw [hml] at hnum; obtain ⟨hu, hs40⟩ := hnum
      exact (mem_hostAddressesOf_v4 c u).2 (Or.inl ⟨hs40, hu⟩)
    | V6 u =>
      rw [hml] at hnum; obtain ⟨hu, hs60⟩ := hnum
      exact (mem_hostAddressesOf_v6 c u).2 (Or.inl ⟨hs60, hu⟩)
  · obtain ⟨-, ⟨A, hA⟩, hmem, hgrp, hzero⟩ :=
      other_facts loc dst c.s4 c.s6 c.addrs hoth hcfg.2.2.2.1 hcfg.2.2.2.2.1 loc hres
    refine ⟨A, hA, ?_, hgrp, hzero⟩
    cases loc with
    | V4 u => exact (mem_hostAddressesOf_v4 c u).2 (Or.inr hmem)
    | V6 u => exact (mem_hostAddressesOf_v6 c u).2 (Or.inr hmem)

variable {mem} in
/-- What `acquiring_of` answers: the socket that holds the bootstrap
permission for a send from 0.0.0.0 to 255.255.255.255 from its port, or none
when no port of the host holding the permission is the send's source port. -/
theorem acquiring_of_spec
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n)
    (src : Option fictionet_core.addresses.Address) (port : U16)
    (dst : fictionet_core.addresses.Address) :
    ∃ r, Udp.acquiring_of mem
        s src port dst = ok r ∧
      (r = none → ∀ a, src = some a → bootSendOf .Acquiring a dst = true →
        q.host.bootstrap.any (fun p => p.port == port.val) = false) ∧
      (∀ j, r = some j → ∃ a sj, src = some a ∧ bootSendOf .Acquiring a dst = true ∧
        j.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) ∧ sj.port = port ∧ port ≠ 0#u16 ∧
        sj.bootstrap = .Acquiring ∧ c.boot = .Acquiring) := by
  have hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i
    exact ⟨o, h⟩
  cases hsrc : src with
  | none => exact ⟨none, by unfold Udp.acquiring_of; simp, (fun _ a h => by cases h), (fun j h => by cases h)⟩
  | some a =>
    cases hbs : bootSendOf .Acquiring a dst
    · refine ⟨none, ?_, fun _ a' ha' hb => ?_, fun j h => by cases h⟩
      · unfold Udp.acquiring_of Udp.acquiring_sender; simp [bootstrap_send_eq, hbs]
      · simp only [Option.some.injEq] at ha'; subst ha'; rw [hbs] at hb; cases hb
    · obtain ⟨r, hr, hiff, hsome⟩ := find_acquiring_spec mem c.boot s hs.bootstrapMode port n
        hs.count hrow
      have hfa : Udp.acquiring_of mem
          s (some a) port dst = ok r := by
        unfold Udp.acquiring_of Udp.acquiring_sender
        rw [← UdpLayerMemory.with_boot mem hs.boot.1]
        simp [bootstrap_send_eq, hbs, hr]
      refine ⟨r, hfa, fun hn a' ha' _ => ?_, fun j hj => ?_⟩
      · subst hn
        cases hany : q.host.bootstrap.any (fun p => p.port == port.val)
        · rfl
        · exfalso
          rw [List.any_eq_true] at hany
          obtain ⟨p, hp, hpp⟩ := hany
          obtain ⟨i, si, hi, hsi, hpi, hbi, hcb, rfl⟩ := (hs.boot.2.1 p).1 hp
          have hport : si.port = port := by
            simp only [portOfSock, beq_iff_eq] at hpp
            exact UScalar.eq_of_val_eq hpp
          have := hiff.2 ⟨by rw [hcb]; rfl, i, si, hi, hsi, hport, by rw [← hport]; exact hpi, hbi⟩
          simp at this
      · obtain ⟨hjn, sj, hsj, hjp, hp0, hjb⟩ := hsome j hj
        have hacq : acquiringOf c.boot = true := (hiff.1 (by rw [hj]; rfl)).1
        refine ⟨a, sj, rfl, hbs, hjn, hsj, hjp, hp0, hjb, ?_⟩
        cases hcb : c.boot
        · rw [hcb] at hacq; cases hacq
        · rfl

/-- An IPv4 address whose octets are all zero is 0.0.0.0. -/
theorem v4_zero_of {u : Std.Array U8 4#usize} (hz : (toAddress (.V4 u)).zero = true) :
    core.num.U32.from_be_bytes u = 0#u32 := by
  obtain ⟨b0, b1, b2, b3, hl⟩ := v4_list u
  have hn := v4_num u b0 b1 b2 b3 hl
  simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hl, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    tn] at hz
  obtain ⟨h0, h1, h2, h3⟩ := hz
  apply UScalar.eq_of_val_eq
  rw [hn]; simp [h0, h1, h2, h3]

/-- An IPv4 address whose octets are all 255 is 255.255.255.255. -/
theorem v4_bcast_of {d : Std.Array U8 4#usize} (hb : (toAddress (.V4 d)).limitedBroadcast = true) :
    core.num.U32.from_be_bytes d = core.num.U32.MAX := by
  obtain ⟨b0, b1, b2, b3, hl⟩ := v4_list d
  have hn := v4_num d b0 b1 b2 b3 hl
  simp only [toAddress, Udp.Host.Address.limitedBroadcast, hl, List.map_cons,
    List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    tn] at hb
  obtain ⟨h0, h1, h2, h3⟩ := hb
  apply UScalar.eq_of_val_eq
  rw [hn, h0, h1, h2, h3]; rfl

/-- `bootSendOf` from the addresses: from the IPv4 unspecified address to the
limited broadcast address. -/
theorem bootSendOf_of {l r : fictionet_core.addresses.Address}
    (hv4 : (toAddress l).isV4 = true) (hz : (toAddress l).zero = true)
    (hb : (toAddress r).limitedBroadcast = true) : bootSendOf .Acquiring l r = true := by
  rcases l with u | u
  · rcases r with d | d
    · simp [bootSendOf, v4_zero_of hz, v4_bcast_of hb]
    · simp [toAddress, Udp.Host.Address.limitedBroadcast] at hb
  · simp [toAddress, Udp.Host.Address.isV4] at hv4

end UdpLayerSim
