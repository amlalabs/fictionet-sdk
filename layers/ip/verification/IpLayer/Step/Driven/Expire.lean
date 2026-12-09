import IpLayer.Lemmas.Expire

/-! # Expiry at the invariant boundary

The expiry transition preserves the IP invariant and extends the formal step
history. Its native clock must not be later than the call time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerExpire IpLayerSend IpLayerV6
open Machines (callNow call_time_eq callNow_val callNow_of_lt)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Expiry at the caller's time, with its invariant and formal step facts. -/
theorem ip_expire_keeps_inv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {l : List Whole.Ev} (now : U64)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hle : s.host.now.val ≤ now.val) :
    ∃ s1 q1 es, Ip.expire mem s now = ok s1 ∧
      IpExpirePost mem c e4 e6 g4 g6 s q (callNow now) s1 q1 es ∧
      (callNow now).val = max (min now.val (U64.max - 1)) s.host.now.val := by
  have hbelow := hinv.nowBelowMax
  set eff := callNow now with heff
  have heffv : eff.val = min now.val (U64.max - 1) := callNow_val now
  have heff_lt : eff.val < U64.max := by rw [heffv]; omega
  have heff_ge : s.host.now.val ≤ eff.val := by rw [heffv]; omega
  obtain ⟨s1, q1, es, P⟩ :=
    ip_expire_spec mem c e4 e6 g4 g6 s q eff hinv hinv6 (hinv.unfinished hrun) heff_ge heff_lt
  have hrun_eq : Ip.expire mem s now = Ip.expire mem s eff := by
    unfold Ip.expire
    rw [call_time_eq, call_time_eq, callNow_of_lt heff_lt]
  have ht : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by
    rw [heffv]; omega
  exact ⟨s1, q1, es, hrun_eq.trans P.run, P, ht⟩

end IpLayerDriven
