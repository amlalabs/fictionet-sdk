import SshRefines.Confirm

/-! # The peer's CHANNEL_OPEN (RFC 4254 sections 5.1, 6.1, 6.3.2, 7.2)

`remote_port_spec` and `incoming_open_allowed_spec`: the Rust admission
test is `SshSpec.incomingOpenAllowed` of the view. `open_failure_spec`: one
CHANNEL_OPEN_FAILURE queued for the service flush. `receive_open_spec`:
`receive_open` is `SshSpec.receiveOpen` of the view, every branch; an
admitted open takes the least free local number, spends an X11 grant, waits
for the application with a notice, and leaves no ready message. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- RFC 4254 section 5.1: the open failure reason codes. -/
theorem reasons : u32 connection.ADMINISTRATIVELY_PROHIBITED = 1 ∧
    u32 connection.UNKNOWN_CHANNEL_TYPE = 3 ∧ u32 connection.RESOURCE_SHORTAGE = 4 := by
  simp only [connection.ADMINISTRATIVELY_PROHIBITED, connection.UNKNOWN_CHANNEL_TYPE,
    connection.RESOURCE_SHORTAGE]
  exact ⟨rfl, rfl, rfl⟩

theorem remote_port_loop_spec (s : engine.Ssh B W A N M) {fs : List (world.Forward B)}
    (h : OrdHolds s.remote_forwards fs) (port : Std.U32) :
    ∀ (k : Nat) (pos : Usize), fs.length - pos.val = k → pos.val ≤ fs.length →
      connection.Ssh.remote_port_loop s port pos =
        ok ((fs.drop pos.val).any (fun f => decide (f.port = port))) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    have stop : ¬ pos < s.remote_forwards.len := by have := h.1; scalar_tac
    rw [connection.Ssh.remote_port_loop]
    simp only [ring.Ordered.impl.len, bind_ok, stop, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro pos hk hp
    have hpx : pos.val < fs.length := by omega
    have go : pos < s.remote_forwards.len := by have := h.1; scalar_tac
    have cap := h.2.1
    have vcap := s.remote_forwards.slots.property
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    have split : fs.drop pos.val = fs[pos.val] :: fs.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    have rest := ih p1 (by omega) (by omega)
    rw [hp1v] at rest
    rw [connection.Ssh.remote_port_loop, split, List.any_cons]
    simp only [ring.Ordered.impl.len, bind_ok, go, ↓reduceIte, OrderedProofs.get_spec h,
      List.getElem?_eq_getElem hpx]
    by_cases same : fs[pos.val].port = port
    · simp [same]
    · simp only [same, ↓reduceIte, hp1, bind_ok, rest, decide_false, Bool.false_or]

/-- RFC 4254 section 7.2: a forwarded open is admitted only on a port we
asked the peer to listen on. -/
theorem remote_port_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (port : Std.U32) :
    connection.Ssh.remote_port bi wi ai s port =
      ok ((view m c s).remoteForwards.any (fun f => f.port == u32 port)) := by
  have h := wf.remoteForwards
  have loop := remote_port_loop_spec s h port _ 0#usize rfl (by simp)
  have z : (0#usize : Usize).val = 0 := rfl
  rw [z, List.drop_zero] at loop
  simp only [connection.Ssh.remote_port, loop, view, List.any_map, Function.comp_def, forward,
    u32_beq]

/-- RFC 4254 sections 6.3.2, 7.2: `incoming_open_allowed` is
`SshSpec.incomingOpenAllowed` of the view. -/
theorem incoming_open_allowed_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (kind : types.ChanType B) :
    connection.Ssh.incoming_open_allowed bi wi ai s kind =
      ok (SshSpec.incomingOpenAllowed (view m c s) (chanType m kind)) := by
  cases kind
  case X11 address port =>
    obtain ⟨r, hr, hrv⟩ := x11_grant_spec bi wi ai m c s wf true
    simp only [connection.Ssh.incoming_open_allowed, hr, bind_ok, chanType,
      SshSpec.incomingOpenAllowed]
    cases hg : SshSpec.x11Grant (view m c s) true with
    | none => rw [hg] at hrv; subst hrv; rfl
    | some g =>
      rw [hg] at hrv
      obtain ⟨key, ch, rfl, _, _⟩ := hrv
      rfl
  case ForwardedTcpip a p oa op =>
    simp only [connection.Ssh.incoming_open_allowed, chanType, SshSpec.incomingOpenAllowed]
    exact remote_port_spec bi wi ai m c s wf p
  all_goals rfl

/-- RFC 4254 section 5.1: a refused open is answered with
CHANNEL_OPEN_FAILURE and empty description and language tag. -/
theorem open_failure_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (ready : (ringList s.ready).length < s.ready.slots.val.length) (peer reason : Std.U32) :
    ∃ s', connection.Ssh.open_failure bi wi ai s peer reason = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = { view m c s with
        ready := (view m c s).ready ++ [.channelOpenFailure (u32 peer) (u32 reason) [] []] } := by
  obtain ⟨e, he, hev⟩ := laws.empty
  obtain ⟨r', hp, hh, hl⟩ := push_spec s.ready _ wf.ready
    (types.Msg.ChannelOpenFailure peer reason e e) ready
  refine ⟨{ s with ready := r' }, by simp [connection.Ssh.open_failure, he, hp],
    { wf with ready := ringWf_of_holds hh, caps := wf.caps.keep rfl rfl rfl rfl hl rfl rfl rfl },
    ⟨rfl, rfl⟩, ?_⟩
  simp [view, ringList_of_holds hh, msg, hev]

/-- RFC 4254 sections 5.1, 6.1, 6.3.2, 7.2: `receive_open` is
`SshSpec.receiveOpen` of the view. -/
theorem receive_open_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c) (lim : Limits s.settings)
    (laws : Laws bi wi ai m c s.world)
    (out : (ringList s.output).length + 1 < s.output.slots.val.length)
    (notices : (ringList s.notices).length < s.notices.slots.val.length)
    (ready : (ringList s.ready).length < s.ready.slots.val.length)
    (peer window maxPacket : Std.U32) (kind : types.ChanType B) :
    ∃ s', connection.Ssh.receive_open bi wi ai s peer window maxPacket kind = ok s' ∧ Wf s' ∧
      Keeps s s' ∧
      view m c s' = SshSpec.receiveOpen c (view m c s) (u32 peer) (u32 window) (u32 maxPacket)
        (chanType m kind) := by
  have fail := fun reason => open_failure_spec bi wi ai m c s wf laws ready peer reason
  have user : (view m c s).auth.user = m.bytes s.auth.user := rfl
  unfold connection.Ssh.receive_open SshSpec.receiveOpen
  rw [peer_free_spec bi wi ai m c s wf peer]
  simp only [bind_ok]
  cases pf : SshSpec.peerFree (view m c s) (u32 peer)
  · obtain ⟨s', h', w', k', v'⟩ := disconnect_spec bi wi ai m c s wf laws out notices
      engine.PROTOCOL_ERROR
    exact ⟨s', by simpa using h', w', k', by rw [v', protocol_error]; rfl⟩
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, laws.supportedChannel]
  cases sc : c.supportedChannel (chanType m kind)
  · obtain ⟨s', h', w', k', v'⟩ := fail connection.UNKNOWN_CHANNEL_TYPE
    exact ⟨s', by simpa using h', w', k', by rw [v']; simp [reasons]⟩
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true,
    incoming_open_allowed_spec bi wi ai m c s wf kind, bind_ok, laws.authorizeOpen, user]
  cases ia : SshSpec.incomingOpenAllowed (view m c s) (chanType m kind)
  · obtain ⟨s', h', w', k', v'⟩ := fail connection.ADMINISTRATIVELY_PROHIBITED
    exact ⟨s', by simpa using h', w', k', by rw [v']; simp [reasons]⟩
  cases ao : c.authorizeOpen (m.bytes s.auth.user) (chanType m kind)
  · obtain ⟨s', h', w', k', v'⟩ := fail connection.ADMINISTRATIVELY_PROHIBITED
    exact ⟨s', by simpa using h', w', k', by rw [v']; simp [reasons]⟩
  simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.or_self]
  obtain ⟨cr, hcr, hcrv⟩ := channel_room_spec bi wi ai m c s wf ag
  have roomIff : SshSpec.channelRoom c (view m c s) ↔
      ¬ c.channelLimit ≤ (view m c s).channels.length + (view m c s).openings.length := by
    simp only [SshSpec.channelRoom]; omega
  simp only [hcr, bind_ok]
  cases hcrb : cr
  · have nr : c.channelLimit ≤ (view m c s).channels.length + (view m c s).openings.length := by
      have h1 : ¬ SshSpec.channelRoom c (view m c s) := fun h => absurd (hcrv.mpr h) (by rw [hcrb]; simp)
      rw [roomIff] at h1; omega
    obtain ⟨s', h', w', k', v'⟩ := fail connection.RESOURCE_SHORTAGE
    exact ⟨s', by simpa using h', w', k', by rw [v']; simp [reasons, nr]⟩
  have chroom : SshSpec.channelRoom c (view m c s) := hcrv.mp hcrb
  have nr : ¬ c.channelLimit ≤ (view m c s).channels.length + (view m c s).openings.length :=
    roomIff.mp chroom
  simp only [↓reduceIte, nr]
  obtain ⟨al, hal, halv⟩ := allocate_spec bi wi ai m c s wf lim
  simp only [hal, bind_ok]
  cases al with
  | none =>
    have nn : SshSpec.allocate (view m c s) = none := by rw [← halv]; rfl
    obtain ⟨s', h', w', k', v'⟩ := fail connection.RESOURCE_SHORTAGE
    exact ⟨s', by simpa using h', w', k', by rw [v', nn]; simp [reasons]⟩
  | some id =>
  have hid : SshSpec.allocate (view m c s) = some (u32 id) := by rw [← halv]; rfl
  rw [hid]
  -- The number is free and below the channel limit.
  obtain ⟨chFree, opFree⟩ := SshSpec.allocate_free hid
  obtain ⟨n, hn, hnid⟩ := Option.map_eq_some_iff.mp hid
  obtain ⟨untaken, nle⟩ := Admission.firstFree_free hn
  have nfits : n < 2 ^ 32 := by
    simp only [SshSpec.channelTaken, Bool.or_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq] at untaken
    exact untaken.1.1
  have idn : id.val = n := by
    rw [← u32_toNat' id, ← hnid, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using nfits)]
  have below : id.val < s.settings.channel_limit.val := by
    have := chroom
    simp only [SshSpec.channelRoom, view, List.length_map] at this nle
    rw [← ag.channelLimit]; omega
  obtain ⟨oks, hoks⟩ := wf.openings
  have oown := own_of_keys hoks (·.id) wf.openingKeys
  have free : id.val ∉ oks := by
    intro mem
    obtain ⟨j, hj', hjk⟩ := List.getElem_of_mem mem
    have hj : j < (slabList s.openings).length := by rw [← hoks.2.1]; exact hj'
    have oid := oown j hj hj'
    rw [hjk] at oid
    apply opFree (opening m (slabList s.openings)[j])
      (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
    simp only [opening]
    rw [UScalar.eq_of_val_eq oid]
  have inside : id.val < s.openings.slots.val.length := by rw [wf.openingSlots]; exact below
  have roomO : (slabList s.openings).length < s.openings.order.val.length := by
    rw [hoks.2.2.2.1, wf.openingSlots]
    have := chroom
    simp only [SshSpec.channelRoom, view, List.length_map] at this
    rw [← ag.channelLimit]; omega
  let o0 : engine.Opening B :=
    { id := id, peer := some peer, window := window, max_packet := maxPacket, kind := kind,
      sent := false }
  obtain ⟨o', hins, hheldO, oslots, _⟩ := insert_spec hoks (UScalar.cast .Usize id) o0
    roomO (by rw [cast_usize_val]; exact inside) (by rw [cast_usize_val]; exact free)
  rw [cast_usize_val] at hheldO
  have olist : slabList o' = slabList s.openings ++ [o0] := slabList_of_holds hheldO
  obtain ⟨chs, hsp, wfsp, vsp⟩ := spend_x11_spec bi wi ai m c s wf kind true
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.notices _ wf.notices
    (types.Notice.OpenRequested id kind) notices
  have oOwn : ∀ j (hj : j < (slabList s.openings ++ [o0]).length)
      (hj' : j < (oks ++ [id.val]).length),
      ((slabList s.openings ++ [o0])[j].id).val = (oks ++ [id.val])[j] := by
    intro j hj hj'
    have lens := hoks.2.1
    by_cases old : j < (slabList s.openings).length
    · rw [List.getElem_append_left old, List.getElem_append_left (by omega)]
      exact oown j old (by omega)
    · simp only [List.length_append, List.length_singleton] at hj hj'
      have last : j = (slabList s.openings).length := by omega
      subst last
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero, lens]
      rfl
  have chIds : ∀ ch ∈ slabList chs, ch.id ≠ id := by
    intro ch mem same
    have inView : channel m ch ∈ (view m c { s with channels := chs }).channels :=
      List.mem_map.mpr ⟨ch, mem, rfl⟩
    rw [vsp] at inView
    obtain ⟨y, hy, ey⟩ := (spent_rest _ _ _).2.2 _ inView
    apply chFree y hy
    rw [← ey]
    simp only [channel, same]
  refine ⟨{ s with channels := chs, notices := r', openings := o' }, ?_,
    { wfsp with
      notices := ringWf_of_holds hheld
      openings := slabWf_of_holds hheldO
      openingSlots := by rw [oslots]; exact wf.openingSlots
      openingKeys := keys_of_own hheldO (·.id) oOwn
      caps := wfsp.caps.keep rfl rfl hlen rfl rfl rfl rfl rfl
      disjoint := fun ch mem o mo => by
        simp only [olist, List.mem_append, List.mem_singleton] at mo
        rcases mo with old | rfl
        · exact wfsp.disjoint ch mem o old
        · exact chIds ch mem }, ⟨rfl, rfl⟩, ?_⟩
  · simp [hsp, chanType_clone laws, lift, hpush, hins, o0]
  · have e1 : view m c { s with channels := chs, notices := r', openings := o' } =
        { view m c { s with channels := chs } with
          openings := (slabList o').map (opening m)
          notices := (ringList r').map (notice m) } := rfl
    obtain ⟨so, -, -⟩ := spent_rest (view m c s) (chanType m kind) true
    have sn : (spent (view m c s) (chanType m kind) true).notices = (view m c s).notices := by
      unfold spent; split <;> rfl
    rw [e1, vsp, olist, ringList_of_holds hheld, List.map_append, List.map_append]
    have e2 : (slabList s.openings).map (opening m) =
        (spent (view m c s) (chanType m kind) true).openings := by rw [so]; rfl
    have e3 : (ringList s.notices).map (notice m) =
        (spent (view m c s) (chanType m kind) true).notices := by rw [sn]; rfl
    rw [e2, e3]
    simp only [List.map_cons, List.map_nil, opening, o0, notice, Option.map_some]
    cases hg : SshSpec.x11Grant (view m c s) true <;> cases hk : chanType m kind <;>
      simp only [spent, hg]

end SshRefines

#print axioms SshRefines.incoming_open_allowed_spec
#print axioms SshRefines.open_failure_spec
#print axioms SshRefines.receive_open_spec
