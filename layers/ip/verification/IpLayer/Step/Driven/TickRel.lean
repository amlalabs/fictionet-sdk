import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Step.Driven.Tick
import IpLayer.Top.Rfc.IpRelClose
import IpLayer.Lemmas.SpecFields.HostStep

/-! # The path-MTU clock keeps the host relation

`Host::path_mtu_clock` keeps `IpRelCore`: when it leaves the host as it
was, with no events; when it moves the clock, with the one silent `age`
event at the call's clock that `ip_tick_keeps_inv` gives, which also moves
the log's latest time to the host's new clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **`Host::path_mtu_clock` keeps the host relation**, its log grown by
events at the call's clock that take nothing, and on time. -/
theorem ip_tick_keeps
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} (now : U64)
    {host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (hrel : IpRelCore mem H c e4 e6 g4 g6 ct s l h)
    (run : Host.path_mtu_clock mem s.host now = ok host') :
    ∃ es, IpRelCore mem H c e4 e6 g4 g6 ct { s with host := host' } (l ++ es) h ∧
      (Whole.wholeAnyIds4 H ipChoices).At
        ((Whole.wholeAnyIds4 H ipChoices).clock l now) es ∧
      Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es
        ((Whole.wholeAnyIds4 H ipChoices).clock l now)
        ((Whole.wholeAnyIds4 H ipChoices).clock l now) := by
  obtain ⟨q, hrq⟩ := hrel
  obtain ⟨host'', run', moved⟩ := ip_tick_keeps_inv mem c e4 e6 g4 g6 now hrq.inv
  obtain rfl : host' = host'' := by
    rw [run, ok.injEq] at run'
    exact run'
  rcases moved with same | ⟨-, hval, ev, qa, A⟩
  · have hs : { s with host := host' } = s := by rw [same]
    rw [hs]
    refine ⟨[], ⟨⟨q, by simpa using hrq⟩, fun _ hx => by simp at hx, ?_⟩⟩
    exact onTime_of_runs mem H c e4 e6 g4 g6 s s l [] q q hrq.runsInit hrq.inv hrq.host.now
      (by simpa using hrq.runsInit) hrq.inv _ (fun _ hx => by simp at hx)
  · let r := Whole.wholeAnyIds4 H ipChoices
    have hclk : r.clock l now = host'.now.val := by
      change max (Machines.callTime now) (r.latest l) = _
      rw [← hrq.now_eq, hval]
      unfold Machines.callTime
      omega
    obtain ⟨hrun1C, hH1⟩ := hrq.snoc A.step
      (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) A.below_nil A.above_nil) (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) A.above_nil)
      (owedAtomic_of_ok A.inv.owedOk)
    have hrun1 := hrun1C.runs
    have hat : r.At (r.clock l now) [ev] := by
      intro x hx t' ht'
      simp only [List.mem_singleton] at hx
      subst hx
      rw [Whole.io_time A.time_eq, Option.some.injEq] at ht'
      rw [hclk, ht']
    have hkept1 := kept_step (xs := []) hrun1 hrq.kept
      (by simp [Machines.Calls.tookBelow, Whole.io_below A.below_nil])
      (by simp [Machines.Calls.tookAbove, Whole.io_above A.above_nil])
      (by simp [Machines.Calls.ups, Whole.io_up A.up_nil])
      (by simp [Machines.Calls.downs, Whole.io_down A.down_nil])
    refine ⟨[ev], ⟨qa,
      { runs := hrun1C, host := hH1, inv := A.inv, v6_entries := ?_, kept := by simpa using hkept1, now_eq := ?_,
        aged := A.aged_eq }⟩, hat, ?_⟩
    · rw [A.state_eq]
      exact hrq.v6_entries
    · change host'.now.val = r.latest (l ++ [ev])
      rw [latest_append, latest_singleton_some _ _ _ (Whole.io_time A.time_eq), ← hrq.now_eq, hval]
      omega
    · exact onTime_of_runs_sound mem H c e4 e6 g4 g6 { s with host := host' } l [ev] q qa hrq.runsInit
        (fun k r hm _ => hrq.inv.sound k r hm) hH1.now hrun1 A.inv.toIpInv0 _ hat

end IpLayerDriven
