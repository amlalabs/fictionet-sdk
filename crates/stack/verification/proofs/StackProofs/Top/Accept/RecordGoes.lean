import StackProofs.Acceptance.Refused
import StackProofs.Acceptance.Sent
import StackProofs.Top.Accept.LinkOctets
import StackProofs.Top.Accept.RecordHop
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.SettingsKept

/-! # The records send a path where IP sends it

`RecordHop.lean` has it of the model's log. Here it is of the records of the model, in the words of the text. -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop LinkLayerState

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin
open RfcFormIpReading (ipAddrOf)

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {r : Records} {t : U64}

/-- What one run of the model's IP log ends in, the text can say of the records. -/
theorem RecordsOf.ip_now (records : RecordsOf n m r) (holds : HoldsSettings s m) {st : IpEvolvedState}
    (run : ControlRun m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st)
    {P : IpEvolvedState → Prop} (here : P st) : IpNow s r P := by
  unfold IpNow ipStart
  rw [holds.ip, records.ipLog]
  exact ⟨st, run.any_start, here⟩

variable (reached : PublicReached p state m) (records : RecordsOf n m r) (holds : HoldsSettings s m) {view : IpHostView}
  (reads : IpReads (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip view)

include reached records holds reads

/-- IP holds the IPv4 source that the records say the host has. -/
theorem holds4_of_records {source : U32} (held : ¬ NotHeld s r (natBytes 4 source.val)) : view.holds4 source = true := by
  obtain ⟨_, run, recorded⟩ := reached.record_hop4 reads
  refine Bool.eq_true_of_not_eq_false fun missing => held (records.ip_now holds run ?_)
  rw [holds.ip]
  simpa [natBytes, missing] using (recorded source).1

/-- So for IPv6. -/
theorem holds6_of_records {source : U128} (held : ¬ NotHeld s r (natBytes 16 source.val)) : view.holds6 source = true := by
  obtain ⟨_, run, -, recorded⟩ := reached.record_hop6 reads
  refine Bool.eq_true_of_not_eq_false fun missing => held (records.ip_now holds run ?_)
  rw [holds.ip]
  simpa [natBytes, missing] using (recorded source).1

/-- IP's next hop for a path from an address the host holds is where its record sends the path. -/
theorem goes4_of_records {source destination hop : U32} {tos : U8} (held : view.holds4 source = true)
    (goes : view.nextHop4 t source destination tos = some hop) (leaves : ¬ StaysHere s r t.val (natBytes 4 destination.val)) :
    GoesTo s r t.val ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ (natBytes 4 hop.val) := by
  obtain ⟨_, run, recorded⟩ := reached.record_hop4 reads
  refine records.ip_now holds run ⟨fun keeps => leaves (records.ip_now holds run (P := (·.Keeps s.ip (s.medium = .Ip) t.val _))
      keeps), ?_⟩
  rw [holds.ip]
  exact ((recorded source).2 held t destination tos _).mpr ⟨hop, goes, rfl⟩

/-- So for IPv6, from every source. -/
theorem goes6_of_records (source : U128) {destination hop : U128} (tos : Nat)
    (goes : view.nextHop6 t destination = some hop) (leaves : ¬ StaysHere s r t.val (natBytes 16 destination.val)) :
    GoesTo s r t.val ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos⟩ (natBytes 16 hop.val) := by
  obtain ⟨_, run, -, recorded⟩ := reached.record_hop6 reads
  have first := (recorded source).2 t destination tos
  rw [goes] at first
  refine records.ip_now holds run ⟨fun keeps => leaves (records.ip_now holds run (P := (·.Keeps s.ip (s.medium = .Ip) t.val _))
      keeps), ?_⟩
  rwa [holds.ip]

end StackAccept
