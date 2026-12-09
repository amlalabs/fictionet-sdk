import IpLayer.Lemmas.Expire
import IpLayer.Top.Rfc.ArrivalPre
import IpLayer.Top.Rfc.IpRelCore

/-! # Bridge I1: `Ip.expire` keeps IP's relation

The stack calls `Ip::expire` itself in `poll_maintenance_now` (`stack/src/lib.rs`), outside
`Takes`/`Layer`/the API, so `ip_meets_rfc` says nothing of it. `ip_expire_keeps`: from a state
related to the log `l` and the calls `h` (`IpRelCore`, the relation `ip_meets_rfc` gives), a call at
`now` no earlier than IP's clock returns, and the state it leaves is related to `l ++ es` and the
same `h`. The events `es` end the reassemblies due at the call's time (RFC 1122 3.3.2, RFC 8200
4.5); they take nothing, give nothing, happen at the call's clock and are on time.

Why `s.host.now ≤ now`: `Ip::end_slot` sets IP's clock to the time it is called at, so a call at a
time behind IP's clock that finds a reassembly overdue then moves the clock back. Native run on
d658cdf29b+ (`layers/ip/tests/suite/far_clock.rs` probe, server 3): a first fragment at 0, a wrap at
70000 (clock 70000, the slot due at 60000 still active), then `expire(60000)`: clock 70000 -> 60000,
slot ended. Called at 70000, 70001 or `u64::MAX` the clock never moves back. The stack calls it at
`last_now`, which IP's clock never passes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerExpire IpLayerTop
open Machines (callNow call_time_eq callNow_val callNow_of_lt)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **Bridge I1.** `Ip.expire` at `now`, from a related state whose clock is not past `now`,
returns; the state it leaves is related to the log grown by the expiry events `es` and to the same
calls; the call's clock is unchanged by them; and they happen at that clock, are on time, and take
and give nothing. -/
theorem ip_expire_keeps
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} (now : U64)
    (hrel : IpRelCore mem c e4 e6 g4 g6 s l h)
    (hle : s.host.now.val ≤ now.val) :
    ∃ s' es, Ip.expire mem s now = ok s' ∧
      IpRelCore mem c e4 e6 g4 g6 s' (l ++ es) h ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock (l ++ es) now =
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) es ∧
      Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now)
        ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) ∧
      ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now) := by
  obtain ⟨q, hrq⟩ := hrel
  have hrun := hrq.runs
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow := hrq.now_eq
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
  have hrun1 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
      (l ++ es) q1 := runs_append_list hrun P.runs
  have hnow1 : (es = [] ∧ s1.host.now.val = s.host.now.val) ∨ (es ≠ [] ∧ s1.host.now.val = eff.val) := by
    by_cases hes : es = []
    · exact Or.inl ⟨hes, by rw [P.none_expired hes]⟩
    · exact Or.inr ⟨hes, P.now_eq hes⟩
  have hF := pre_facts mem c e4 e6 g4 g6 now eff.val hrun hinv hkept hnow ht hrun1 P.inv
    (fun e he => ⟨(P.io e he).below, (P.io e he).above, (P.io e he).up, (P.io e he).down,
      (P.io e he).time⟩) hnow1
  have hclk : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).clock l now = eff.val := by
    unfold Machines.Rfc.clock Machines.callTime; rw [← hnow]; omega
  refine ⟨s1, es, by rw [hrun_eq]; exact P.run,
    ⟨q1, { runs := hrun1, inv := P.inv, v6_entries := P.inv6, kept := hF.kept, now_eq := hF.now_eq }⟩,
    hF.clock_eq, hF.at_clock, hF.on_time, ?_⟩
  intro e he
  rw [hclk]
  exact P.io e he

end IpLayerDriven
