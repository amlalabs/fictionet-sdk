import LinkLayer.Top.Form.Broadcasts
import LinkLayer.Top.Form.Rule
import LinkLayer.Top.Form.StartTick
import LinkLayer.Top.Form.Station
import StackProofs.Acceptance.LinkRules
import StackProofs.Top.Accept.RecordsOf

/-! # Bridge from the link layer's evolving form to the acceptance text's link rules

`LinkConfigStep` in the link layer's published form and `LinkStep` in the acceptance text track the
same evolving settings (broadcasts, station hardware address, learned neighbours) and the same
protocol steps, with `linkEventOf` translating each event of the model's log into an event of the
text's log.

`linkConfigRuns_to_linkRuns` transports any run of `LinkConfigStep` into a run of `LinkStep` over
the mapped log. `linkRuns_of_drop_start_tick` combines that transport with dropping the initial
constructor tick via `LinkLayerForm.runs_start_tick`. -/

open Aeneas Aeneas.Std Result
open LinkLayerForm
open Machines

set_option autoImplicit false

namespace StackAccept

/-- The acceptance text's link host state corresponding to a `LinkConfigState`. -/
def linkHostOf (cs : LinkConfigState) : LinkHost where
  broadcasts := cs.broadcasts
  station := ⟨cs.address.hw, cs.address.mac, cs.address.individual⟩
  state := cs.state

theorem linkHostOf_init (c₀ : _root_.Link.Calls.Config) :
    linkHostOf (linkConfigInit c₀) = LinkHost.first c₀ := rfl

theorem linkHostOf_settings (c₀ : _root_.Link.Calls.Config) (cs : LinkConfigState) :
    (linkHostOf cs).settings c₀ = effectiveConfig c₀ cs := rfl

private theorem beBytes4_eq_natBytes4 (n : Nat) :
    (Wire.beBytes 4 n).map _root_.Link.ofWire = FictionetSpec.Ip.natBytes 4 n := by
  simp only [Wire.beBytes, Wire.byte, _root_.Link.ofWire, FictionetSpec.Ip.natBytes,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil]
  have ofMod (k : Nat) : UInt8.ofBitVec (BitVec.ofNat 8 k) = UInt8.ofNat (k % 256) := by
    apply UInt8.eq_of_toBitVec_eq
    simp [UInt8.ofNat, BitVec.ofNat_eq_ofNat, Nat.mod_mod]
  simp [ofMod]

private theorem filterBroadcastArp_eq_noBroadcast (c₀ : _root_.Link.Calls.Config)
    (cs : LinkConfigState) (bs : List _root_.Link.Bytes) :
    filterBroadcastArp (LinkDriven.withBroadcasts c₀ bs) cs.state =
      noBroadcast ({ linkHostOf cs with broadcasts := bs }.settings c₀) cs.state := by
  have pred : ∀ p : _root_.Link.Bytes × Nat,
      (!isIpv4BroadcastBool (LinkDriven.withBroadcasts c₀ bs).station p.1) =
        decide (¬ ({ linkHostOf cs with broadcasts := bs }.settings c₀).station.isIpv4Broadcast p.1) := by
    intro p
    have hiff := isIpv4BroadcastBool_eq_true_iff (LinkDriven.withBroadcasts c₀ bs).station p.1
    have same : (LinkDriven.withBroadcasts c₀ bs).station.isIpv4Broadcast p.1 ↔
        ({ linkHostOf cs with broadcasts := bs }.settings c₀).station.isIpv4Broadcast p.1 := Iff.rfl
    cases hb : isIpv4BroadcastBool (LinkDriven.withBroadcasts c₀ bs).station p.1 with
    | true =>
      have htrue := same.mp (hiff.mp hb)
      simp [htrue]
    | false =>
      have hfalse : ¬ ({ linkHostOf cs with broadcasts := bs }.settings c₀).station.isIpv4Broadcast p.1 :=
        fun h => by rw [hiff.mpr (same.mpr h)] at hb; cases hb
      simp [hfalse]
  simp only [filterBroadcastArp, noBroadcast, pred]

private theorem taughtState_eq_withNeighbour (q : _root_.Link.Calls.State) (address : U32)
    (mac : Std.Array U8 6#usize) (clock : U64) (same : clock.val = q.arp.clock) :
    taughtState q address mac clock =
      withNeighbour (FictionetSpec.Ip.natBytes 4 address.val) (mac.val.map _root_.Link.ofWire) q := by
  change { q with arp := { q.arp with table :=
    q.arp.table.filter (fun entry => decide (entry.1.spa ≠ (Wire.beBytes 4 address.val).map _root_.Link.ofWire)) ++
      [(⟨0x0800, (Wire.beBytes 4 address.val).map _root_.Link.ofWire, mac.val.map _root_.Link.ofWire⟩, clock.val)] } } = _
  rw [beBytes4_eq_natBytes4, same]
  rfl

/-- Every step of `LinkConfigStep` maps under `linkEventOf` to a step of `LinkStep`. -/
theorem linkConfigStep_to_linkStep {c₀ : _root_.Link.Calls.Config} {cs cs' : LinkConfigState}
    {e : LinkConfigEv} (step : LinkConfigStep c₀ cs e cs') :
    LinkStep c₀ (linkHostOf cs) (linkEventOf e) (linkHostOf cs') := by
  cases e with
  | normal ev =>
    obtain ⟨hstep, hb, ha⟩ := step
    have hhost : linkHostOf cs' = { linkHostOf cs with state := cs'.state } := by
      cases cs; cases cs'; simp only [linkHostOf] at *; subst hb; subst ha; rfl
    cases ev with
    | address4 rq =>
      exact ⟨cs'.state, hstep, hhost⟩
    | request t rq own reports =>
      exact ⟨cs'.state, hstep, hhost⟩
    | _ =>
      exact ⟨rfl, cs'.state, hstep, hhost⟩
  | directAddress4 rq =>
    obtain ⟨hstep, hb, ha⟩ := step
    have hhost : linkHostOf cs' = { linkHostOf cs with state := cs'.state } := by
      cases cs; cases cs'; simp only [linkHostOf] at *; subst hb; subst ha; rfl
    exact ⟨cs'.state, hstep, hhost⟩
  | directSetIpv4Broadcasts bs =>
    subst step
    simp only [linkEventOf, LinkStep, linkHostOf, filterBroadcastArp_eq_noBroadcast]
  | directRequest6 t rq own reports =>
    obtain ⟨hstep, hb, ha⟩ := step
    have hhost : linkHostOf cs' = { linkHostOf cs with state := cs'.state } := by
      cases cs; cases cs'; simp only [linkHostOf] at *; subst hb; subst ha; rfl
    exact ⟨cs'.state, hstep, hhost⟩
  | directSetAddress address =>
    subst step
    rfl
  | directLearn4 address mac clock =>
    obtain ⟨hclk, rfl⟩ := step
    simp only [linkEventOf, LinkStep, linkHostOf, taughtState_eq_withNeighbour _ _ _ _ hclk]

/-- Every run of `LinkConfigStep` transports to a run of `LinkStep` over `l.map linkEventOf`. -/
theorem linkConfigRuns_to_linkRuns {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv}
    {cs : LinkConfigState}
    (runs : Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    Rfc.Runs (· = LinkHost.first c₀) (LinkStep c₀) (l.map linkEventOf) (linkHostOf cs) := by
  induction runs with
  | nil start =>
    subst start
    exact .nil rfl
  | snoc _ step ih =>
    rw [List.map_append, List.map_cons, List.map_nil]
    exact .snoc ih (linkConfigStep_to_linkStep step)

/-- Dropping a leading constructor tick before a later timed event preserves transport to `LinkStep`. -/
theorem linkRuns_of_drop_start_tick {c₀ : _root_.Link.Calls.Config} {t₀ t : Nat}
    {pre rest : List LinkConfigEv} {e : LinkConfigEv} {cs : LinkConfigState}
    (settles : ∀ x ∈ pre, Settles x) (timed : (linkConfigRfc c₀).time e = some t) (le : t₀ ≤ t)
    (runs : Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀)
      (.normal (.tick t₀) :: (pre ++ e :: rest)) cs) :
    Rfc.Runs (· = LinkHost.first c₀) (LinkStep c₀) ((pre ++ e :: rest).map linkEventOf) (linkHostOf cs) :=
  linkConfigRuns_to_linkRuns ((runs_start_tick settles timed le cs).mp runs)

#print axioms linkConfigStep_to_linkStep
#print axioms linkConfigRuns_to_linkRuns
#print axioms linkRuns_of_drop_start_tick

end StackAccept
