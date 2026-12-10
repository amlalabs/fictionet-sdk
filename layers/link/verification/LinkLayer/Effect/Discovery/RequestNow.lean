import LinkLayer.Lemmas.Nd.NowRs

/-! # `Link::request` keeps the link's clock

`Link::request` installs or withdraws an IPv6 address of the interface. It
reads the time it is given but never sets the link's clock (`now`): only
`Link::advance` does. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkEffect

private theorem withdraw_own_now {s s' : ArrayLink} {address : U128}
    (run : discovery.Link.withdraw_own Mem s address = ok s') : s'.now = s.now := by
  unfold discovery.Link.withdraw_own at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run; rfl
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    try simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run; rfl

private theorem withdraw_now {s s' : ArrayLink} {address : U128}
    (run : discovery.Link.withdraw Mem s address = ok s') : s'.now = s.now := by
  unfold discovery.Link.withdraw at run
  obtain ⟨_, dropped, run⟩ := Library.bind_ok_inv run
  exact (withdraw_own_now run).trans (drop_owed_na_now_rs dropped).1

private theorem new_own_now {s s' : ArrayLink} {now : U64} {address : U128}
    {anycast : Bool} {own : nd.Own}
    (run : discovery.Link.new_own Mem s now address anycast = ok (own, s')) :
    s'.now = s.now := by
  unfold discovery.Link.new_own at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  try simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    try simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, scheduled, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_inj run)).2
    exact (schedule_now_rs scheduled).1
  · cases (Prod.mk.inj (Library.ok_inj run)).2; rfl

private theorem install_now {s s' : ArrayLink} {now : U64} {address : U128} {anycast : Bool}
    (run : discovery.Link.install Mem s now address anycast = ok s') : s'.now = s.now := by
  unfold discovery.Link.install at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run; rfl
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨s1, dropped, run⟩ := Library.bind_ok_inv run
    have one : s1.now = s.now := by
      split at dropped
      · cases Library.ok_inj dropped; rfl
      · exact (drop_owed_na_now_rs dropped).1
    obtain ⟨s2, withdrawn, run⟩ := Library.bind_ok_inv run
    have two : s2.now = s.now := (withdraw_own_now withdrawn).trans one
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · cases Library.ok_inj run; exact two
    · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      try simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      try simp only [Std.uncurry_apply_pair] at run
      obtain ⟨s3, enabled, run⟩ := Library.bind_ok_inv run
      have three : s3.now = s.now := by
        split at enabled
        · obtain ⟨_, -, enabled⟩ := Library.bind_ok_inv enabled
          obtain ⟨⟨_, _⟩, -, enabled⟩ := Library.bind_ok_inv enabled
          try simp only [Std.uncurry_apply_pair] at enabled
          obtain ⟨_, -, enabled⟩ := Library.bind_ok_inv enabled
          obtain ⟨_, -, enabled⟩ := Library.bind_ok_inv enabled
          obtain ⟨_, -, enabled⟩ := Library.bind_ok_inv enabled
          exact (schedule_now_rs enabled).1.trans two
        · cases Library.ok_inj enabled; exact two
      obtain ⟨⟨_, s4⟩, owned, run⟩ := Library.bind_ok_inv run
      try simp only [Std.uncurry_apply_pair] at run
      have four : s4.now = s.now := (new_own_now owned).trans three
      obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      try simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      try simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      try simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, owed, run⟩ := Library.bind_ok_inv run
        try simp only [Std.uncurry_apply_pair] at run
        cases Library.ok_inj run
        exact (owe_up_now_rs owed).1.trans four
      · cases Library.ok_inj run; exact four

/-- `Link::request` keeps the link's clock. -/
theorem request_now {s s' : ArrayLink} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (run : discovery.Link.request Mem s now rq = ok s') : s'.now = s.now := by
  unfold discovery.Link.request at run
  cases rq with
  | Install _ _ _ _ =>
    dsimp only at run
    split at run
    · cases Library.ok_inj run; rfl
    · exact install_now run
  | Withdraw _ => exact withdraw_now run

end LinkEffect
