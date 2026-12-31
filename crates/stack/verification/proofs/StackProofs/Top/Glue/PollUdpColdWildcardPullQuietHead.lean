import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import UdpLayer.Top.PullSelect
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect

/-! # An ordinary datagram that `Udp.pull` does not leave queued

`RetainedSendOf.head_verdict`: native code refuses it, since the host does not hold its source, and the run allows
that refusal. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

theorem RetainedSendOf.head_verdict {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk
      mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg}
    {s : Udp UM U P Rows Addr} {ports boots : List Udp.Host.ReceivePort} {n i : Usize} {m : Meta}
    {pay : List U8} {packet : Udp.Host.PendingSend}
    (config : SimConfig mem c s.source4 s.source6 s.addresses)
    (mode : s.bootstrap.mode = c.boot) (boot : BootOk mem c s.rows boots n)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (first : Udp.first mem s i = ok (some m))
    (send : RetainedSendOf c ports boots pay m packet) (cannot : CanGo mem s m false) :
    Verdict mem s i m false ∧
      RetainedSendAllowed (sendFactsOf c ports boots packet.request) packet.taken (.refused .sourceNotLocal) := by
  have copied := (first_copy_ok mem _ _ _).mpr first
  have reads : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i =>
    let ⟨o, _, acc⟩ := laws.law.agree s.rows i; ⟨o, acc.row⟩
  have unspec : unspecified_source mem m s.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
    rw [← UdpLayerMemory.with_boot mem boot.mode]
    exact unspecified_source_spec mem c.boot m s.bootstrap mode
  obtain ⟨o, hEnt, hSp, _, _, _, hKind⟩ := send.outbound
  by_cases hU : (unspecOf m.entry && acquiringOf c.boot) = true
  · have hus : unspecified_source mem m s.bootstrap = ok true := by rw [unspec, hU]
    obtain ⟨b, hb, hbv⟩ : ∃ b, Udp.boots mem s m = ok b ∧
        (b = true ↔ (bootOf m.entry && acquiringOf c.boot) = true ∧
          BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n m) := by
      rw [← UdpLayerMemory.with_boot mem boot.mode]
      exact boots_spec mem c.boot s mode m n count reads
    obtain rfl : b = false := by
      cases cannot with
      | acquiring _ no => exact Library.ok_inj (hb.symm.trans no)
      | sourced no _ => cases Library.ok_inj (hus.symm.trans no)
    refine ⟨.unspecified copied hus, ?_⟩
    have hAcq : c.boot = .Acquiring := by
      cases hc : c.boot <;> simp [hc, acquiringOf] at hU; rfl
    rcases hKind with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, _, _, _⟩
    · have notNow : ¬ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n m := fun hBn =>
        Bool.false_ne_true (hbv.mpr ⟨by simp [hEnt, hbs.unspecified, bootOf, hAcq, acquiringOf], hBn⟩)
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
    obtain rfl : b = false := by
      cases cannot with
      | acquiring no _ => cases Library.ok_inj (hus.symm.trans no)
      | sourced _ no => exact Library.ok_inj (hb.symm.trans no)
    obtain ⟨hNz, hAbs, hChk⟩ : (toAddress m.local).zero = false ∧ toAddress m.local ∉ hostAddressesOf c ∧
        UdpEffect.checkOf c.s4 c.s6 c.addrs m.local = .Unchecked := by
      rcases hKind with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨_, hNz, hAbs, hChk⟩
      · exact absurd (by simp [hEnt, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]) hU
      · exact absurd (by simp [hEnt, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]) hU
      · exact (Bool.false_ne_true (hbv.mpr (Or.inl (by simp [hEnt, hH, checkedOf])))).elim
      · exact ⟨hNz, hAbs, hChk⟩
    have held : Udp.held_source mem s m = ok false := by
      unfold Udp.held_source
      simp only [send.sameFamily, bind_ok, config.source4, config.source6, UdpEffect.check_eq config.addresses, hChk,
        Bool.and_false]
    exact ⟨.specified copied hus held, retainedSendAllowed_refuses_ordinary_lost_sourceNotLocal send.reported hNz hAbs⟩

#print axioms RetainedSendOf.head_verdict

end StackGlue.Poll
