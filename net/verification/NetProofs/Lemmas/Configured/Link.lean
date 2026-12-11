import NetProofs.Lemmas.Configured.LinkStart
import NetProofs.Lemmas.Configured.LinkLoop4
import NetProofs.Lemmas.Configured.LinkLoop6
import NetProofs.Lemmas.Configured.StackKeepsLink
import StackProofs.Effect.AddressCount
import StackProofs.Effect.Stack.Configure
import StackProofs.Effect.Stack.DrainLinkUp
import LinkLayer.Step.Driven.Broadcasts.Native

/-! # The link as `net` configures it at the start

`net` builds its stack (`NetTopCore.netStackNew`) and calls
`Stack::configure` once. Take a relation that meets the link's RFC spec at
every list of directed broadcasts, and that `set_ipv4_broadcasts` moves to
the list it set on a link only configured so far (the conjuncts of
`LinkDriven.link_driven_meets_rfc`). It relates the configured link, at the
first four directed broadcasts of the IPv4 addresses IP took, to a log and
to what crossed, and what crossed is API calls and what went up: every call
`configure` makes on the link is `address4`, `set_ipv4_broadcasts`,
`request` at the link's clock, or a `pull` of an owed notice. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

/-- **The link as `net` configures it.** After `Stack::new`, `set_loopback`
and one `configure` that accepted the addresses, a relation that meets the
link's spec at every list of directed broadcasts, starts at `Link::new`'s
state and follows `set_ipv4_broadcasts` relates the configured link, at the
first four directed broadcasts of the IPv4 addresses `Host::add4` took, to a
log and to what crossed, and only API calls and what went up crossed. -/
theorem configured_link {R MB : Usize}
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize}
    {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack R MB}
    {addrs4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize} {routing : Routing}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (created : NetTopCore.netStackNew R MB medium address mtu loopback sources = ok (some st₀))
    (configured : Stack.configure st₀ addrs4 n4 addrs6 n6 routing = ok (true, st))
    {Rel : List _root_.Link.Bytes → LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev →
      LinkDriven.Crossed → Prop}
    (init : Rel [] st₀.link [] [])
    (meets : ∀ bc, ∃ (B U W D : Type) (r : Machines.Rfc _root_.Link.Calls.Ev B U W D),
      ∃ rd bound back backUp sized sizedDown,
      Machines.Calls.MeetsRfc LinkLayerState.linkTakes LinkLayerState.linkApi r rd bound back backUp
        (Rel bc) sized sizedDown)
    (broadcasts : ∀ bc {s s' l h} (bs : Slice U32), Rel bc s l h → LinkDriven.CallsOnly h →
      s.neighbours_used = 0#usize → fictionet_layer_link.Link.set_ipv4_broadcasts LinkLayerState.Mem s bs = ok s' →
      Rel ((bs.val.take (min s.broadcasts_capacity.val 4)).map LinkLayerState.bytes4) s' l h) :
    ∃ hf taken bs l h,
      Took { st₀.ip.host with v4_len := 0#usize } (addrs4.val.take (min n4.val 8)) hf taken ∧
      Directed taken bs ∧
      Rel ((bs.take 4).map LinkLayerState.bytes4) st.link l h ∧ LinkDriven.CallsOnly h := by
  obtain ⟨lastNow, linkNow, used, noAddr, room⟩ := start_link mtuLo mtuHi created
  rw [StackEffect.configure_eq] at configured
  obtain ⟨len4, count4, c1⟩ := Library.bind_ok_inv configured
  obtain ⟨len6, -, c2⟩ := Library.bind_ok_inv c1
  obtain ⟨_, -, c3⟩ := Library.bind_ok_inv c2
  obtain ⟨_, -, c4⟩ := Library.bind_ok_inv c3
  obtain ⟨valid, -, c5⟩ := Library.bind_ok_inv c4
  cases valid
  · rw [ite_eq_right Bool.false_ne_true] at c5
    cases (Prod.mk.inj (Library.ok_inj c5)).1
  rw [ite_eq_left rfl] at c5
  -- No IPv4 address to withdraw: the link is `Stack::new`'s.
  obtain ⟨t0, loop0, c6⟩ := Library.bind_ok_inv c5
  have none0 : ¬ (st₀.link.addresses_len > 0#usize) := by
    rw [noAddr]
    simp
  rw [StackEffect.configure_loop0_eq, ite_eq_right none0] at loop0
  cases Library.ok_inj loop0
  try simp only [Std.uncurry_apply_pair] at c6
  -- The IPv4 loop.
  obtain ⟨⟨host, link, bc1, cnt⟩, loop1, c7⟩ := Library.bind_ok_inv c6
  try simp only [Std.uncurry_apply_pair] at c7
  have len4v : len4.val = min n4.val 8 := StackEffect.address_count_val count4
  have held0 : Held4 (Rel []) st₀.link := ⟨⟨[], [], init, fun _ hx => by cases hx⟩, used, linkNow, room⟩
  obtain ⟨taken, bs, took, dir, ⟨⟨l1, h1, rel1, calls1⟩, used1, now1, room1⟩, cntLe, slice⟩ :=
    loop4_link (P := Held4 (Rel [])) (fun held run => held4_address4 (meets []) held run) addrs4 len4
      (by omega) _ _ _ _ _ _ _ _ _ _ rfl (by simp) (by simp)
      loop1 held0
  have took0 : Took { st₀.ip.host with v4_len := 0#usize } (addrs4.val.take (min n4.val 8)) host
      taken := by
    rw [← len4v]
    exact took
  have slice0 : bc1.val.take cnt.val = bs.take 4 := slice.trans rfl
  -- The directed broadcasts the loop kept.
  obtain ⟨s2, index, c8⟩ := Library.bind_ok_inv c7
  have s2v : s2.val = bs.take 4 := by
    have same : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U32)) bc1 { «end» := cnt } =
        core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := cnt } bc1.to_slice := rfl
    obtain ⟨sl, hsl, hslv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := cnt }
        bc1.to_slice (by simp [Slice.length, Std.Array.val_to_slice]; omega))
    rw [same, hsl] at index
    cases Library.ok_inj index
    rw [← slice0]
    simpa [Std.Array.val_to_slice] using hslv.1
  obtain ⟨link2, set, c9⟩ := Library.bind_ok_inv c8
  have rel2 := broadcasts [] s2 rel1 calls1 used1 set
  have kept : s2.val.take (min link.broadcasts_capacity.val 4) = bs.take 4 := by
    rw [room1, s2v, List.take_take]
    rfl
  rw [kept] at rel2
  have now2 : link2.now = st₀.last_now := by
    obtain ⟨_, _, _, -, eq⟩ := LinkDriven.set_broadcasts_unused LinkLayerState.Mem link link2 s2 used1 set
    rw [eq, lastNow]
    exact now1
  -- The IPv6 loops.
  obtain ⟨link3, loop2, c10⟩ := Library.bind_ok_inv c9
  have held3 := loop6_install
    (P := fun s => Held (Rel ((bs.take 4).map LinkLayerState.bytes4)) s ∧ s.now = st₀.last_now)
    (fun held run => held_request_at (meets ((bs.take 4).map LinkLayerState.bytes4)) held run)
    addrs6 len6 _ link2 link3 0#usize rfl ⟨⟨l1, h1, rel2, calls1⟩, now2⟩ loop2
  obtain ⟨t3, loop3, c11⟩ := Library.bind_ok_inv c10
  obtain ⟨link4, ⟨held4, -⟩, rfl⟩ := loop6_withdraw (meets ((bs.take 4).map LinkLayerState.bytes4)) addrs6 st₀.last_now len6 link3 0#usize
    loop3 held3
  try simp only [StackEffect.loop3Fields, Std.uncurry_apply_pair] at c11
  -- IP's routes, then `configure6`, which keeps the link.
  obtain ⟨_, -, c12⟩ := Library.bind_ok_inv c11
  obtain ⟨_, -, c13⟩ := Library.bind_ok_inv c12
  obtain ⟨self1, conf6, c14⟩ := Library.bind_ok_inv c13
  have link5 : self1.link = link4 := configure6_link conf6
  -- The drain of owed notices, then `sync_link_due`.
  obtain ⟨self2, drained, c15⟩ := Library.bind_ok_inv c14
  obtain ⟨self3, synced, c16⟩ := Library.bind_ok_inv c15
  cases (Prod.mk.inj (Library.ok_inj c16)).2
  have held6 : Held (Rel ((bs.take 4).map LinkLayerState.bytes4)) self2.link := by
    split at drained
    · rw [StackEffect.drain_link_up_eq] at drained
      obtain ⟨⟨_, _, _⟩, drainLoop, drained⟩ := Library.bind_ok_inv drained
      try simp only [Std.uncurry_apply_pair] at drained
      rw [sync_link_due_link drained]
      exact drain_held (meets ((bs.take 4).map LinkLayerState.bytes4)) _ self1.link _ _ _ drainLoop
        (by rw [link5]; exact held4)
    · cases Library.ok_inj drained
      rw [link5]
      exact held4
  obtain ⟨l, h, rel, calls⟩ := held6
  refine ⟨_, taken, bs, l, h, took0, dir, ?_, calls⟩
  rw [sync_link_due_link synced]
  exact rel

end NetConfigured
