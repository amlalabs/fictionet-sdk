import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietSelect
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect

/-! # An ordinary head that `Udp.pull` may not leave queued

`RetainedSendOf.head_verdict`: native code either leaves the head for `prepare`,
or refuses it with `DoesNotFit` or `SourceNotLocal`, and the run allows that
refusal. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- The refusal of an ordinary head `m`: its report, its reason, and the native verdict. -/
structure UdpHeadRefusal (mem : memory.Memory UM U P Rows Addr) (s : Udp UM U P Rows Addr) (i : Usize)
    (f : Udp.Host.SendFacts) (packet : Udp.Host.PendingSend)
    (notLocal : Bool) (why : Udp.Host.SendRefusal) : Prop where
  verdict : Verdict mem s i false false notLocal
  reason : (notLocal = false ∧ why = .doesNotFit) ∨ (notLocal = true ∧ why = .sourceNotLocal)
  allowed : RetainedSendAllowed f packet.taken (.refused why)

theorem RetainedSendOf.head_verdict {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk
      mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg}
    {s : Udp UM U P Rows Addr} {ports boots : List Udp.Host.ReceivePort} {n i : Usize} {m : Meta}
    {pay : List U8} {packet : Udp.Host.PendingSend}
    (config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses s.send_error s.send_error_at)
    (mode : s.bootstrap.mode = c.boot) (boot : BootOk mem c s.rows boots n)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (first : Udp.first mem s i = ok (some m))
    (send : RetainedSendOf c ports boots pay m packet)
    (bound : m.offset.val + m.len.val ≤ pay.length) :
    ∃ b, udpHeadSendable mem s m = ok b ∧
      (b = false → ∃ notLocal why,
        UdpHeadRefusal mem s i (sendFactsOf c ports boots packet.request) packet notLocal why) := by
  have copied := (first_copy_ok mem _ _ _).mpr first
  have reads : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i =>
    let ⟨o, _, acc⟩ := laws.law.agree s.rows i; ⟨o, acc.row⟩
  have unspec : unspecified_source mem m s.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
    rw [← UdpLayerMemory.with_boot mem boot.mode]
    exact unspecified_source_spec mem c.boot m s.bootstrap mode
  obtain ⟨fit, hFit, _⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
  have unfitAllowed : fit = false →
      RetainedSendAllowed (sendFactsOf c ports boots packet.request) packet.taken (.refused .doesNotFit) := by
    rintro rfl
    have notFit : ¬ Udp.Host.SendFits (sendFactsOf c ports boots packet.request) packet.request := by
      intro hF
      have hT := (send.fits_family_iff bound).mpr hF
      rw [config.size4_max, config.size6_max, hT] at hFit
      cases Library.ok_inj hFit
    exact (retainedSendAllowed_agrees_with_existing_on_compatible send.reported).1.mpr
      (current_rfc_replay_unfit_doesNotFit notFit).1
  obtain ⟨o, hEnt, hSp, _, _, _, hKind⟩ := send.outbound
  by_cases hU : (unspecOf m.entry && acquiringOf c.boot) = true
  · have hus : unspecified_source mem m s.bootstrap = ok true := by rw [unspec, hU]
    obtain ⟨b, hb, hbv⟩ : ∃ b, Udp.sendable_unspecified mem s m = ok b ∧
        (b = true ↔ (bootOf m.entry && acquiringOf c.boot) = true ∧
          BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n m ∧
          fits_family m.remote m.len s.size4_max s.size6_max = ok true) := by
      rw [← UdpLayerMemory.with_boot mem boot.mode]
      exact sendable_unspecified_spec mem c.boot s mode m n count reads
    refine ⟨b, by simp [udpHeadSendable, hus, hb], ?_⟩
    rintro rfl
    have verdict : Verdict mem s i false false fit := .unspecified copied hus hFit
    cases fit with
    | false => exact ⟨_, _, verdict, Or.inl ⟨rfl, rfl⟩, unfitAllowed rfl⟩
    | true =>
      refine ⟨_, _, verdict, Or.inr ⟨rfl, rfl⟩, ?_⟩
      have hAcq : c.boot = .Acquiring := by
        cases hc : c.boot <;> simp [hc, acquiringOf] at hU; rfl
      rcases hKind with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, _, _, _⟩
      · have notNow : ¬ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n m := fun hBn =>
          Bool.false_ne_true (hbv.mpr ⟨by simp [hEnt, hbs.unspecified, bootOf, hAcq, acquiringOf], hBn, hFit⟩)
        have hBootF : (sendFactsOf c ports boots packet.request).bootstrap = false := by
          cases hBf : (sendFactsOf c ports boots packet.request).bootstrap with
          | false => rfl
          | true =>
            exfalso; apply notNow
            simp only [sendFactsOf, List.any_eq_true, beq_iff_eq] at hBf
            obtain ⟨bp, hBpMem, hBpEq⟩ := hBf
            obtain ⟨j, sj, hba, rfl⟩ := (boot.ports bp).mp hBpMem
            change sj.port.val = packet.request.srcPort at hBpEq
            have hPort : sj.port = o.srcPort := UScalar.eq_of_val_eq (hBpEq.trans hSp.symm)
            refine ⟨hbs.boot_send, j, sj, ⟨hba.lt, hba.row, ?_, ?_, hba.acquiring⟩⟩
            · simpa only [hEnt, portOfEntry] using hPort
            · simpa only [hEnt, portOfEntry, ← hPort] using hba.bound
        exact ((retainedSendAllowed_agrees_with_existing_on_compatible send.reported).2.1 hbs.asked _).mpr
          (current_rfc_replay_bootstrapRevoked_refuse send.reported hbs.asked hbs.zero (Or.inr hBootF)).1
      · have hEndT : packet.taken.ended = true := by
          rw [send.ended]; simp [revokedEntry, hEnt, hrv.revoked]
        exact ((retainedSendAllowed_agrees_with_existing_on_compatible send.reported).2.1 hrv.boot.asked _).mpr
          (current_rfc_replay_bootstrapRevoked_refuse send.reported hrv.boot.asked hrv.boot.zero (Or.inl hEndT)).1
      · exfalso; simp [hEnt, hH, unspecOf] at hU
      · exfalso; simp [hEnt, hW, unspecOf] at hU
  · have hus : unspecified_source mem m s.bootstrap = ok false := by rw [unspec]; simpa using hU
    obtain ⟨b, hb, hbv⟩ := sendable_spec mem s m
    refine ⟨b, by simp [udpHeadSendable, hus, hb], ?_⟩
    rintro rfl
    have hNz : (toAddress m.local).zero = false := by
      rcases hKind with hbs | hrv | ⟨_, _, hNz, _⟩ | ⟨_, hNz, _, _⟩
      · exact absurd (by simp [hEnt, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]) hU
      · exact absurd (by simp [hEnt, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]) hU
      · exact hNz
      · exact hNz
    have awaits : Udp.awaits_source mem s m = ok false := accepted_ordinary_never_awaits_source mem s m hNz
    cases fit with
    | false =>
      have held := held_source_false_of_unfit mem s m c.addrs config.addresses hFit
      have verdict : Verdict mem s i false false false := by
        simpa using Verdict.specified copied hus held awaits hFit
      exact ⟨false, _, verdict, Or.inl ⟨rfl, rfl⟩, unfitAllowed rfl⟩
    | true =>
      obtain ⟨hW, hAbs, hChk⟩ : o.check = .Withdrawn ∧ toAddress m.local ∉ hostAddressesOf c ∧
          UdpEffect.checkOf c.s4 c.s6 c.addrs m.local = .Unchecked := by
        rcases hKind with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, _, hAbs, hChk⟩
        · exact absurd (by simp [hEnt, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]) hU
        · exact absurd (by simp [hEnt, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]) hU
        · exact (Bool.false_ne_true (hbv.mpr ⟨Or.inl (by simp [hEnt, hH, checkedOf]), hFit⟩)).elim
        · exact ⟨hW, hAbs, hChk⟩
      have held : Udp.held_source mem s m = ok false := by
        unfold Udp.held_source
        rw [send.sameFamily, bind_ok, config.source4, config.source6,
          UdpEffect.check_eq config.addresses, hChk, bind_ok, bind_ok, hFit, bind_ok]; rfl
      have withdrawn : withdrawnOf m.entry = true := by simp [hEnt, hW, withdrawnOf]
      have verdict : Verdict mem s i false false true := by
        simpa [withdrawn] using Verdict.specified copied hus held awaits hFit
      exact ⟨true, _, verdict, Or.inr ⟨rfl, rfl⟩,
        retainedSendAllowed_refuses_ordinary_lost_sourceNotLocal send.reported hNz hAbs⟩

#print axioms RetainedSendOf.head_verdict

end StackGlue.Poll
