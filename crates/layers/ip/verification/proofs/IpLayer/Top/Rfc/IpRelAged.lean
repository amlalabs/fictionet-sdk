import IpLayer.Lemmas.Age
import IpLayer.Top.Rfc.IpRelClose

/-! # The host's clock goes on and its estimates age, on the relation of a host to the rules -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerId4 IpLayerSend
open FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {H : Whole.Hosts} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {ct : Whole.State → Prop} {zeroOk : FictionetSpec.Ip.Host.Zero → Prop} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {l : List Whole.Ev} {h : List IpEv} {q qa : Whole.State} {ev : Whole.Ev}

/-- The silent `age` event `ev` at the clock of `s'`, which is no earlier than that of `s`, relates `s'` to the rules. Between
the two no Identification was drawn. -/
theorem IpRelAt.aged_to (rel : IpRelAt mem H c e4 e6 g4 g6 ct zeroOk s l h q)
    (age : IpLayerAge.AgeAt mem c e4 e6 g4 g6 s' q s'.host.now.val ev qa) (idle : (hostIds s.host).Idle (hostIds s'.host)) :
    IpRelAt mem H c e4 e6 g4 g6 ct zeroOk s' (l ++ [ev]) h qa := by
  obtain ⟨runs, host⟩ := rel.snoc age.step
    (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) age.below_nil age.above_nil)
    (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) age.above_nil) (.silent age.silent4 idle)
  have kept := kept_step (xs := []) runs.runs rel.kept
    (by simp [Machines.Calls.tookBelow, Whole.io_below age.below_nil])
    (by simp [Machines.Calls.tookAbove, Whole.io_above age.above_nil])
    (by simp [Machines.Calls.ups, Whole.io_up age.up_nil])
    (by simp [Machines.Calls.downs, Whole.io_down age.down_nil])
  have later : s.host.now.val ≤ s'.host.now.val := idle.now
  exact {
    runs, host, inv := age.inv, kept := by simpa using kept, aged := age.aged_eq
    v6_entries := by rw [age.state_eq]; exact rel.v6_entries
    now_eq := by
      rw [latest_append, latest_singleton_some _ _ _ (Whole.io_time age.time_eq), ← rel.now_eq]
      omega }

end IpLayerTop
