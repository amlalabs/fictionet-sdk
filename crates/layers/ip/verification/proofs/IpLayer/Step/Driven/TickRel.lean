import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Step.Driven.Tick
import IpLayer.Top.Rfc.IpRelAged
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
  rcases moved with same | ⟨shape, hval, ev, qa, A⟩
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
    have at_ := hrq.aged_to A (IpLayerId4.hostIds_idle (by rw [shape]) (hval ▸ Nat.le_max_left _ _))
    have hat : r.At (r.clock l now) [ev] := by
      intro x hx t' ht'
      simp only [List.mem_singleton] at hx
      subst hx
      rw [Whole.io_time A.time_eq, Option.some.injEq] at ht'
      rw [hclk, ht']
    exact ⟨[ev], ⟨qa, at_⟩, hat, onTime_of_runs_sound mem H c e4 e6 g4 g6 { s with host := host' } l [ev] q qa hrq.runsInit
      (fun k r hm _ => hrq.inv.sound k r hm) at_.host.now at_.runsInit A.inv.toIpInv0 _ hat⟩

end IpLayerDriven
