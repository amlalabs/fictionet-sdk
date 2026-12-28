import UdpLayer.Top.CallForm
import UdpLayer.Top.QueuesKept
import UdpLayer.Step.NoHangs.Deferred
import UdpLayer.Step.NoHangs.Emit
import UdpLayer.Step.NoHangs.Unsent
import UdpLayer.Step.NoHangs.Pull
import UdpLayer.Step.NoHangs.Rest
import UdpLayer.Step.NoHangs.Prepare
import CoreProofs.Lemmas.NoHangs

/-! # UDP does not hang

`udp_no_hangs`: on every state `udp_meets_rfc`'s relation relates, the UDP
layer polled with no input at one time sends or rests within `udpTicks` moves
(the places of all its send queues), the moves at one time end, and a due layer that
sends nothing rests with no wake or with `U64.MAX - 1` (the layer below
decides) (`Machines.Calls.NoHangs`).

The measures (`Lemmas/NoHangs/Measure.lean`):
* silent moves are at most `free`: a deferral makes one more datagram wait
  at `now` (`deferred_lowers`), and an unsent datagram was free
  (`free_of_prepare_some`) and leaves its error waiting (`unsent_lowers`), so
  nothing else is silent (`errs_of_prepare_some`); a rest never leaves a wake
  that has come (`rest_wake`);
* every move lowers `(places + 1) * (2 * burst + errs) + free`: a record handed
  up (`up_lowers`), an emit (`emit_lowers`) and an unsent datagram lower
  `2 * burst + errs`, a deferral lowers `free` (at most the `places` of all send
  queues, `free_le_slots`);
* the rank is 1 while the wake is short of `U64.MAX - 1`, else 0. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerSim UdpLayerNoHangs
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- UDP's bound on silent moves at one time: the places of all send queues,
`entries` for each socket of the arena it was built on. -/
noncomputable def udpTicks (rows : R) (entries : Nat) : Nat :=
  Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst rows * entries

/-- **UDP does not hang.** From any state built by `Udp.new`, for every
lawful storage instance: the relation of `udp_meets_rfc`, and on the states it
relates `Machines.Calls.NoHangs` with `udpTicks` silent moves. -/
theorem udp_no_hangs
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
          (Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
            config.payload_bytes host.ephemeral_key
            (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
            ephemeral_draw))
        Udp.Host.udpResolutionReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        Rel (arrivalEvidence := some Udp.Host.udpArrivalEvidence) ∧
      NoHangs (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        (fun s => ∃ l h, Rel s l h) (udpTicks mem arenas.rows config.entries.val) := by
  intro v4 v6 s4
  have hM' : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst :=
    Lawful.of_chain hM
  have hP' : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst :=
    Lawful.of_chain hP
  have hRows' : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    have ⟨agree, write, past, none_back⟩ := hRows
    ⟨RowsLaw.of_chain _ ⟨agree, write⟩, past, none_back⟩
  obtain ⟨Meets, start_, meets, c, n, facts, hfs, hslot, stands⟩ :=
    udp_meets_rfc_sim mem hM hP hRows config host arenas s₀ start
  have hm := meets.restrict (queues_within_kept (E := config.entries.val) (T := config.payload_bytes.val) hM' hP' hRows'
    fun ⟨l, h, r⟩ => stands _ l h r)
  have ⟨_, _, sim₀⟩ := stands _ _ _ start_
  generalize same_ : (fun s l h => Meets s l h ∧ QueuesWithin mem config.entries.val config.payload_bytes.val s) = Rel at hm
  refine ⟨Rel, by rw [← same_]; exact ⟨start_, queues_within_new hRows start sim₀⟩, hm, ?_⟩
  have hsim : ∀ s l h, Rel s l h → ∃ q ups, Sim mem c s q ups n := fun s l h r => stands s l h (same_ ▸ r).1
  have within : ∀ s l h, Rel s l h → QueuesWithin mem config.entries.val config.payload_bytes.val s := fun s l h r => (same_ ▸ r).2
  have keepS : ∀ {now : U64} {s s' : Udp X M P R AD} {sent : Bool}, (∃ l h, Rel s l h) →
      Machines.Calls.Step (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem) now s sent s' →
      ∃ l h, Rel s' l h :=
    fun p st => keepsStep_of_meetsRfc hm p st
  have keepR : ∀ {now : U64} {s s' : Udp X M P R AD}, (∃ l h, Rel s l h) →
      Rest (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem) now s s' → ∃ l h, Rel s' l h :=
    fun p re => keepsRest_of_meetsRfc hm p re
  have toSim : ∀ {s}, (∃ l h, Rel s l h) → ∃ q ups, Sim mem c s q ups n :=
    fun ⟨l, h, r⟩ => hsim _ l h r
  have hmax : 2 ≤ U64.max := by simp [U64.max_eq]
  -- A poll that finds nothing leaves no wake that has come.
  have noRest : ∀ {now : U64} {s s' : Udp X M P R AD} {w : U64}, now.val < U64.max / 2 →
      (∃ l h, Rel s l h) → Rest (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem) now s s' →
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s' = ok w →
      w.val ≤ now.val → False := by
    intro now s s' w hnow p ⟨s1, hp, hpl⟩ hw hle
    obtain ⟨q, ups, hs⟩ := toSim p
    rcases rest_wake mem hM' hP' hRows' facts hfs hs hp hpl hw with e | e
    · have : w.val = U64.max := by rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
      omega
    · omega
  -- While an error waits, no move at one time is silent.
  have quiet : ∀ {now : U64} {s s' : Udp X M P R AD}, (∃ l h, Rel s l h) → errs s = 1 →
      ¬ Machines.Calls.Step (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem) now s false s' := by
    intro now s s' p he st
    obtain ⟨q, ups, hs⟩ := toSim p
    cases st with
    | taken e => exact pull_not_taken mem hM' hP' hRows' facts hfs hs e
    | unsent e _ => have := errs_of_prepare_some mem hM' hP' hRows' hs e; omega
    | deferred e _ => have := errs_of_prepare_some mem hM' hP' hRows' hs e; omega
  have zeroRun : ∀ {now : U64} {s s' : Udp X M P R AD} {k : Nat}, now.val < U64.max / 2 →
      Silent (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem) now s k s' → (∃ l h, Rel s l h) → errs s = 1 → k = 0 := by
    intro now s s' k hnow run p he
    cases run with
    | nil => rfl
    | step st _ => exact absurd st (quiet p he)
    | rest re ew le _ _ => exact (noRest hnow p re ew le).elim
  -- Silent moves are at most `free`.
  have silentLe : ∀ {now : U64} {s s' : Udp X M P R AD} {k : Nat}, now.val < U64.max / 2 →
      Silent (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem) now s k s' → (∃ l h, Rel s l h) →
      k ≤ free mem n now s := by
    intro now s s' k hnow run
    induction run with
    | nil => intro _; exact Nat.zero_le _
    | @step s s₁ s' k st rest ih =>
      intro p
      obtain ⟨q, ups, hs⟩ := toSim p
      have p₁ := keepS p st
      cases st with
      | taken e => exact (pull_not_taken mem hM' hP' hRows' facts hfs hs e).elim
      | unsent e u =>
        have h1 := (unsent_lowers mem hM' hP' hRows' facts hfs hs e u).2
        have h0 := free_of_prepare_some mem hM' hP' hRows' hs e
        have := zeroRun hnow rest p₁ h1
        omega
      | deferred e d =>
        have hlt := (deferred_lowers mem hM' hP' hRows' hs (by omega) e d).1
        have := ih p₁
        omega
    | rest re ew le _ _ _ => intro p; exact (noRest hnow p re ew le).elim
  have silentKeeps : ∀ {now : U64} {s s' : Udp X M P R AD} {k : Nat},
      Silent (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem) now s k s' → (∃ l h, Rel s l h) → ∃ l h, Rel s' l h := by
    intro now s s' k run
    induction run with
    | nil => exact id
    | step st _ ih => exact fun p => ih (keepS p st)
    | rest re _ _ _ _ ih => exact fun p => ih (keepR p re)
  -- No more datagrams are free than the send queues have places.
  let places := Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows * config.entries.val
  have freeLe : ∀ {s : Udp X M P R AD} (now : U64), (∃ l h, Rel s l h) → free mem n now s ≤ places := by
    intro s now ⟨l, h, r⟩
    obtain ⟨q, ups, hs⟩ := hsim s l h r
    exact (free_le_slots mem hRows' hs.count (within s l h r) now).trans_eq (by rw [hs.slots, hslot])
  classical
  refine { keepsStep := keepS, keepsRest := keepR, silent := ?_, ends := ?_, wakes := ?_ }
  · intro now s s' hnow p run
    have hk := silentLe hnow run p
    have := freeLe now p
    unfold udpTicks at hk
    omega
  · refine ⟨fun now s => (places + 1) * (2 * burst mem n s + errs s) + free mem n now s, ?_, ?_⟩
    · intro now s s' sent hnow p st
      obtain ⟨q, ups, hs⟩ := toSim p
      have hf' := freeLe now (keepS p st)
      cases st with
      | taken e => exact (pull_not_taken mem hM' hP' hRows' facts hfs hs e).elim
      | up e => exact lex_lt (up_lowers mem hM' hP' hRows' facts hfs hs e) hf'
      | emit e len w => exact lex_lt (emit_lowers mem hM' hP' hRows' facts hfs hs e len w) hf'
      | unsent e u => exact lex_lt (unsent_lowers mem hM' hP' hRows' facts hfs hs e u).1 hf'
      | deferred e d =>
        obtain ⟨hlt, hb, he⟩ := deferred_lowers mem hM' hP' hRows' hs (by omega) e d
        show (places + 1) * (2 * burst mem n _ + errs _) + free mem n now _ <
          (places + 1) * (2 * burst mem n s + errs s) + free mem n now s
        rw [hb, he]
        omega
    · intro now s s' w hnow p re ew le _
      exact (noRest hnow p re ew le).elim
  · refine ⟨fun s => if ∃ w, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok w ∧
        w.val < U64.max - 1 then 1 else 0, ?_, ?_, ?_⟩
    · intro now s s' w hnow _ ew le _
      have : (∃ w, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok w ∧
          w.val < U64.max - 1) := ⟨w, ew, by omega⟩
      simp only [this, ↓reduceIte]
      split <;> omega
    · intro now s s' w hnow _ ew le _
      have : (∃ w, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok w ∧
          w.val < U64.max - 1) := ⟨w, ew, by omega⟩
      simp only [this, ↓reduceIte]
      split <;> omega
    · intro now s s₁ s' k w w' hnow p ew le run re ew' lt
      obtain ⟨s2, hp, hpl⟩ := re
      obtain ⟨q, ups, hs₁⟩ := toSim (silentKeeps run.silent p)
      rcases rest_wake mem hM' hP' hRows' facts hfs hs₁ hp hpl ew' with e | e
      · left; rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
      · right
        have hs1 : (∃ w, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok w ∧
            w.val < U64.max - 1) := ⟨w, ew, by omega⟩
        have hs' : ¬ (∃ w, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s' = ok w ∧
            w.val < U64.max - 1) := by
          rintro ⟨w'', ew'', hlt⟩
          have := ew''.symm.trans ew'
          rw [Result.ok.injEq] at this
          subst this
          omega
        simp only [hs1, hs', ↓reduceIte]
        omega

#print axioms udp_no_hangs

end UdpLayerTop
