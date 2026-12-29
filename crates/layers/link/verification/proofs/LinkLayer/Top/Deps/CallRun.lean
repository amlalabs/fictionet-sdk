import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.TopDeps

/-! # What a public call and a `want` do once the clock stands at their time -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c : _root_.Link.Calls.Config} {s : lm.State} {now now1 : U64} {q1 : _root_.Link.Calls.State}

/-- `call` at `now` answers `x`: its events `es` after the clock moved to `now1`. -/
structure CallRun (c : _root_.Link.Calls.Config) (s : lm.State) (now now1 : U64) (q1 : _root_.Link.Calls.State)
    (call : fictionet_interface_packets.LinkCall) (x : fictionet_interface_packets.LinkAnswer) (s' : lm.State)
    (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.call lm.mem s now call = ok (x, s')
  runs : Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es q'
  below_nil : es.flatMap (_root_.Link.Calls.rfc c).below = []
  above_eq : es.flatMap (_root_.Link.Calls.rfc c).above = [readLinkCall call]
  up_eq : es.flatMap (_root_.Link.Calls.rfc c).up = [readLinkAnswer x]
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val
  inv : StateInv c s' q'
  solicit_at : SolicitAtInv s'
  clean : CleanAt c { s with now := now1 } q1 now1.val → CleanAt c s' q' now1.val

/-- One untimed event that answers `call`. -/
private theorem callRun_of_step {call : fictionet_interface_packets.LinkCall}
    {x : fictionet_interface_packets.LinkAnswer} {s' : lm.State} {e : _root_.Link.Calls.Ev}
    {q' : _root_.Link.Calls.State} (run : fictionet_layer_link.Link.call lm.mem s now call = ok (x, s'))
    (step : _root_.Link.Calls.Step c q1 e q') (below : (_root_.Link.Calls.rfc c).below e = [])
    (above : (_root_.Link.Calls.rfc c).above e = [readLinkCall call])
    (up : (_root_.Link.Calls.rfc c).up e = [readLinkAnswer x]) (down : (_root_.Link.Calls.rfc c).down e = [])
    (untimed : (_root_.Link.Calls.rfc c).time e = none) (inv : StateInv c s' q') (solicit : SolicitAtInv s')
    (clean : CleanAt c { s with now := now1 } q1 now1.val → CleanAt c s' q' now1.val) :
    CallRun c s now now1 q1 call x s' [e] q' where
  run := run
  runs := runs_single step
  below_nil := by simp [below]
  above_eq := by simp [above]
  up_eq := by simp [up]
  down_nil := by simp [down]
  time_ok := by simp [untimed]
  inv := inv
  solicit_at := solicit
  clean := clean

theorem call_run (deps : TopDeps (lm := lm) c) (advanced : now1 = if callNow now > s.now then callNow now else s.now)
    (inv : StateInv c { s with now := now1 } q1) (solicit : SolicitAtInv s)
    (call : fictionet_interface_packets.LinkCall) : ∃ x s' es q', CallRun c s now now1 q1 call x s' es q' := by
  have solicit1 : SolicitAtInv { s with now := now1 } := solicitAtInv_tick solicit now1
  have moved : fictionet_layer_link.Link.advance lm.mem s now = ok { s with now := now1 } := by
    rw [advanced]; exact LinkLayerState.advance_spec s now
  cases call with
  | Address4 rq =>
    obtain ⟨s', q', post⟩ := address4_spec_with_frame inv rq
    obtain ⟨nd, -, clock⟩ := address4_step_keeps post.step
    refine ⟨.Done, s', _, q', callRun_of_step ?_ post.step rfl rfl rfl rfl rfl post.inv
      (solicitAtInv_of_rsFields (by rw [post.frame]) solicit1) fun clean => ?_⟩
    · rw [fictionet_layer_link.Link.call, moved, Std.bind_ok]; simp only [post.run, Std.bind_ok]
    · exact cleanAt_of_nd_eq clean clock.ge (by rw [nd]; exact nd_with_missed_false clean.1)
        (by rw [nd]; exact clean.1) (by rw [post.frame])
        (address4_owedNds inv.addrs4_len inv.owed_start_lt inv.owed_len_le post.run)
  | Address rq =>
    obtain ⟨s', es, q', post⟩ := deps.request_spec inv rq
    exact ⟨.Done, s', es, q',
      { post with
        run := by rw [fictionet_layer_link.Link.call, moved, Std.bind_ok]; simp only [post.run, Std.bind_ok]
        solicit_at := request_preserves_solicitAtInv post.run solicit1 }⟩
  | Confirm confirm =>
    obtain ⟨s', es, q', post⟩ := deps.confirm6_spec inv confirm
    exact ⟨.Done, s', es, q',
      { post with
        run := by rw [fictionet_layer_link.Link.call, moved, Std.bind_ok]; simp only [post.run, Std.bind_ok]
        solicit_at := solicitAtInv_of_rsFields (confirm6_rs_eq post.run) solicit1 }⟩
  | Report address =>
    obtain ⟨report, ran, same⟩ := LinkLayerNdCore.report_spec inv address
    have step : _root_.Link.Calls.Step c q1 (.queryReport (bytes16 address) (report.map readAddressReport)) q1 :=
      ⟨same, rfl⟩
    cases report <;>
      exact ⟨_, _, _, q1, callRun_of_step (by rw [fictionet_layer_link.Link.call, moved, Std.bind_ok]; simp only [ran, Std.bind_ok]; rfl) step
        rfl rfl rfl rfl rfl inv solicit1 id⟩
  | Parameters =>
    obtain ⟨parameters, ran, same⟩ := LinkLayerNdCore.parameters_spec inv
    exact ⟨_, _, _, q1, callRun_of_step (by rw [fictionet_layer_link.Link.call, moved, Std.bind_ok]; simp only [ran, Std.bind_ok]; rfl)
      (e := .queryParameters (readParameters parameters))
      ⟨⟨_, LinkLayerNdCore.selectedRouter_default inv, same⟩, rfl⟩ rfl rfl rfl rfl rfl inv solicit1 id⟩

/-- A `want` for an IPv4 next hop is a lookup at the call's time. -/
theorem want_v4 {rq : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} {s' : lm.State}
    (medium : s.medium = .Ethernet) (advanced : now1 = if callNow now > s.now then callNow now else s.now)
    (v4 : rq.next_hop = .V4 hop)
    (run : Link.resolve4 lm.mem { s with now := now1 } now1 (core.num.U32.from_be_bytes hop) = ok s') :
    lm.layer.want s now rq = ok s' := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem s now rq = _
  rw [fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want, medium]
  simp only [Std.bind_ok, LinkLayerState.advance_spec, v4, lift, ← advanced, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  rwa [show ({ s with medium := .Ethernet, now := now1 } : lm.State) = { s with now := now1 } by rw [← medium]]

/-- The same for an IPv6 next hop. -/
theorem want_v6 {rq : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize} {s' : lm.State}
    (medium : s.medium = .Ethernet) (advanced : now1 = if callNow now > s.now then callNow now else s.now)
    (v6 : rq.next_hop = .V6 hop)
    (run : discovery.Link.resolve6 lm.mem { s with now := now1 } now1 (core.num.U128.from_be_bytes hop) = ok s') :
    lm.layer.want s now rq = ok s' := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem s now rq = _
  rw [fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want, medium]
  simp only [Std.bind_ok, LinkLayerState.advance_spec, v6, lift, ← advanced, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  rwa [show ({ s with medium := .Ethernet, now := now1 } : lm.State) = { s with now := now1 } by rw [← medium]]

end LinkLayerTop
