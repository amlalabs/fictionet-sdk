import LinkLayer.Effect.Wanted
import LinkLayer.Effect.EmitSteps
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Prepare

/-! # What the host asks for goes, and nothing else it could ask -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
  {s t t' : Link M A N O N6 R6 D6 Ow OU}
  {header : fictionet_core.layer.Header fictionet_interface_frames.Device} {now : U64} {out out' : Slice U8}

private theorem PrepareArp.goes (tail : PrepareArp mem now s (some header) t) (at_ : now = s.now) :
    ¬ ArpIdle mem t out := fun arp => by
  subst at_
  cases tail with | request late run =>
  cases (request_header_effect mem _ _ _).mp run with | scanned _ fail scan =>
  obtain ⟨rfl, -, _, _, wanted, len, found⟩ := scan.ready_of_some
  have same := fail_due_arp_frame mem fail
  rw [← show t.now = s.now by rw [same]] at wanted
  obtain ⟨⟨⟩, -⟩ | ⟨-, -, -, _, wanted', len'⟩ := write_request_framed (arp (by rw [same]; exact Nat.le_of_not_lt late))
  exact found ((Library.ok_inj (wanted.symm.trans wanted')).trans (Library.ok_inj (len'.symm.trans len)))

private theorem PrepareArp.rests (tail : PrepareArp mem now s none t) (at_ : now = s.now) (late : t.now ≥ t.arp_due) :
    Link.write_request mem t out ≠ ok (true, t', out') := fun run => by
  subst at_
  obtain ⟨_, _, wanted', len', found⟩ := write_request_found run
  cases tail with
  | quiet early => exact absurd early (Nat.not_lt.mpr late)
  | request _ run =>
    cases (request_header_effect mem _ _ _).mp run with
    | early early => exact absurd early (Nat.not_lt.mpr late)
    | scanned _ fail scan => cases scan with | idle wanted len none_ =>
      have clock := congrArg (·.now) (fail_due_arp_frame mem fail)
      rw [← clock] at wanted
      exact found ((Library.ok_inj (wanted'.symm.trans (wanted_same mem (by rfl) (by rfl) wanted))).trans
        (none_.trans (Library.ok_inj (len.symm.trans len'))))

/-- Where the host asks nothing, no ARP request goes. -/
theorem PrepareAsk.rests (ask : PrepareAsk mem s none t) (late : t.now ≥ t.arp_due) :
    Link.write_request mem t out ≠ ok (true, t', out') := by
  cases ask with | due _ _ _ _ tail | idle _ tail => exact tail.rests rfl late

private theorem not_idle {len : Usize} (due : s.now ≥ s.due) (ready : discovery.Link.nd_ready_len mem s s.now = ok len)
    (some_ : len > 0#usize) : ¬ NdIdle mem s out := fun nd => by
  obtain ⟨⟨⟩, -⟩ | ⟨-, -, -, quiet⟩ := write_nd_ready_discovery (nd due)
  obtain rfl := Library.ok_inj (ready.symm.trans quiet)
  exact absurd some_ (by decide)

private theorem PrepareArp.len (tail : PrepareArp mem now s (some header) t) : header.len = MIN_FRAME := by
  cases tail with | request _ run =>
  cases (request_header_effect mem _ _ _).mp run with | scanned _ _ scan => rw [scan.ready_of_some.2.1]

/-- What the host asks for while no frame of Neighbor Discovery goes is as long as an ARP request. -/
theorem PrepareAsk.arp_len (ask : PrepareAsk mem s (some header) t) (nd : NdIdle mem t out) :
    header.len = MIN_FRAME := by
  cases ask with
  | nd due ready some_ => exact absurd nd (not_idle due ready some_)
  | due _ _ _ _ tail | idle _ tail => exact tail.len

/-- A frame the host asks for is one of Neighbor Discovery or an ARP request that `emit` writes. -/
theorem PrepareAsk.goes (ask : PrepareAsk mem s (some header) t) (nd : NdIdle mem t out) : ¬ ArpIdle mem t out := by
  cases ask with
  | nd due ready some_ => exact absurd nd (not_idle due ready some_)
  | due _ _ _ _ tail => exact tail.goes rfl
  | idle _ tail => exact tail.goes rfl

end LinkEffect
