import NetProofs.Acceptance.Sample

/-! # Wrong builders do not meet the statement of a new network

Each is `native` with another `build`: `Builder::build` itself on other settings, on another device,
or with its answer changed. Nothing under `Builder::build` is named. The refutations use the
statement and what the stack's constructors do with their settings (`StartReads.lean`).

A builder that is wrong only in the network it gives is refused with the premise `room`: the
allocator gives the memory of the limits tried. Without it there is no network to be wrong. A builder
that is wrong in an error is refused with no premise.

`swapsSecrets` is refused with one more premise, that `native` meets the statement: a swap loses
nothing, so the statement of the wrong builder alone does not tell the two apart. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

/-- `native`, whose `build` runs on other settings, limits and time. -/
def over (settings : NetConfig → NetConfig) (limits : NetLimits → NetLimits) (clock : time.Instant → time.Instant) :
    Makers :=
  { native with build := fun driver b device now =>
      native.build driver { b with config := settings b.config, limits := limits b.limits } device (clock now) }

/-- The network is made at time 0, whatever time the caller gave. -/
def atZero := over id id fun _ => ⟨0#i64⟩
/-- No want of UDP ports is ever told. -/
def anyPorts := over id (fun limits => { limits with udp := { limits.udp with sockets := 0#usize } }) id
/-- The receive limit is always 1500 octets. -/
def fixedLimit := over (fun config => { config with receive_limit := 1500#usize }) id id
/-- An Ethernet device is taken for bare IP: the hardware address is dropped. -/
def dropsHardware := over (fun config => { config with hardware := .Ip }) id id
/-- Any Ethernet address, also of a group, is taken, and made another. -/
def anyStation := over (fun config => { config with hardware := match config.hardware with | .Ip => .Ip | _ => station }) id id
/-- The key for SYN cookies is dropped. -/
def dropsCookies := over (fun config => { config with cookie_key := none }) id id
/-- One secret serves two uses: the UDP ports are drawn with the key of the sequence numbers. -/
def sharesSecret := over (fun config => { config with udp_ports := some ⟨config.isn_key.seed⟩ }) id id
/-- Without a source of UDP ports the key is one of ones, and the caller is not told. -/
def ownKey := over (fun config => { config with udp_ports := some (config.udp_ports.getD ⟨key 1#u8⟩) }) id id
/-- The key of the sequence numbers and the key of the UDP ports change places. -/
def swapsSecrets := over (fun config => { config with
  isn_key := ⟨(config.udp_ports.getD ⟨config.isn_key.seed⟩).seed⟩, udp_ports := some ⟨config.isn_key.seed⟩ }) id id

private theorem ported (config : NetConfig) (limits : NetLimits) (is : config.udp_ports.isSome) :
    PortsGiven config limits := fun _ => is

private abbrev asked (acquire : Bool) (config : NetConfig) (limits : NetLimits) : Builder acquire R0 M0 := ⟨config, limits⟩

theorem atZero_refuted (room : Room sizes) : ¬ NewNetworkMeets atZero := by
  intro meets
  obtain ⟨_, _, _, a, b, one, two⟩ := twice meets (one := plain) (two := plain) (then_ := ⟨0#i64⟩) (after := ⟨1#i64⟩)
    (limits := few) (ported _ _ rfl) serves_bare few_good room rfl
  have := (one.now.symm.trans (now_shown a).symm).trans ((now_shown b).trans two.now)
  exact absurd (congrArg (·.micros) this) (by decide)

theorem anyPorts_refuted : ¬ NewNetworkMeets anyPorts := by
  intro meets
  let none_ : NetConfig := { plain with udp_ports := none }
  -- With sockets and no ports the caller must be told.
  obtain ⟨answer, run, right, -⟩ := meets.build R0 M0 (quiet (bareCaps 1500#usize)) (asked false none_ few) false _ rfl ⟨0#i64⟩
  have told := no_ports right fun given => absurd (given (by decide)) (by decide)
  -- Without sockets nothing is told, and it is the same run.
  obtain ⟨answer', run', right', -⟩ := meets.build R0 M0 (quiet (bareCaps 1500#usize)) (asked false none_ idle) false _ rfl ⟨0#i64⟩
  have same : anyPorts.build (quiet (bareCaps 1500#usize)) (asked false none_ few) false ⟨0#i64⟩ = ok (answer', false) := run'
  cases (Prod.mk.inj (Library.ok_inj (run.symm.trans same))).1
  subst told
  exact right' fun no => absurd rfl no

theorem fixedLimit_refuted (room : Room sizes) : ¬ NewNetworkMeets fixedLimit := by
  intro meets
  obtain ⟨_, _, _, a, b, one, two⟩ := twice meets (one := plain) (two := { plain with receive_limit := 9000#usize })
    (then_ := ⟨0#i64⟩) (after := ⟨0#i64⟩) (limits := few) (ported _ _ rfl) serves_bare few_good room rfl
  have := (one.receiveLimit.symm.trans (limit_shown a).symm).trans ((limit_shown b).trans two.receiveLimit)
  exact absurd (congrArg (·.val) this) (by decide)

theorem dropsHardware_refuted : ¬ NewNetworkMeets dropsHardware := by
  intro meets
  -- Without an address the Ethernet device must be refused.
  obtain ⟨answer, run, right, -⟩ := meets.build R0 M0 (quiet (etherCaps 1000#usize))
    (asked false plain few) false _ rfl ⟨0#i64⟩
  have told := no_device right (ported _ _ rfl) serves_no_ether_bare
  -- With a station's address it may not be, and it is the same run.
  obtain ⟨answer', run', right', -⟩ := meets.build R0 M0 (quiet (etherCaps 1000#usize))
    (asked false { plain with hardware := station } few) false _ rfl ⟨0#i64⟩
  have same : dropsHardware.build (quiet (etherCaps 1000#usize)) (asked false plain few) false
      ⟨0#i64⟩ = ok (answer', false) := run'
  cases (Prod.mk.inj (Library.ok_inj (run.symm.trans same))).1
  subst told
  exact right'.2 serves_ether

theorem anyStation_refuted : ¬ NewNetworkMeets anyStation := by
  intro meets
  -- The address of a group must be refused.
  obtain ⟨answer, run, right, -⟩ := meets.build R0 M0 (quiet (etherCaps 1000#usize))
    (asked false { plain with hardware := group } few) false _ rfl ⟨0#i64⟩
  have told := no_device right (ported _ _ rfl) serves_no_group
  -- A station's may not be, and it is the same run.
  obtain ⟨answer', run', right', -⟩ := meets.build R0 M0 (quiet (etherCaps 1000#usize))
    (asked false { plain with hardware := station } few) false _ rfl ⟨0#i64⟩
  have same : anyStation.build (quiet (etherCaps 1000#usize)) (asked false { plain with hardware := group } few) false
      ⟨0#i64⟩ = ok (answer', false) := run'
  cases (Prod.mk.inj (Library.ok_inj (run.symm.trans same))).1
  subst told
  exact right'.2 serves_ether

theorem dropsCookies_refuted (room : Room sizes) : ¬ NewNetworkMeets dropsCookies := by
  intro meets
  obtain ⟨_, _, _, a, b, one, two⟩ := twice meets (one := plain) (two := { plain with cookie_key := some ⟨key 1#u8⟩ })
    (then_ := ⟨0#i64⟩) (after := ⟨0#i64⟩) (limits := few) (ported _ _ rfl) serves_bare few_good room rfl
  have := (cookie_shown a).symm.trans (cookie_shown b)
  rw [one.cookieKey, two.cookieKey] at this
  exact absurd this (by decide)

theorem sharesSecret_refuted (room : Room sizes) : ¬ NewNetworkMeets sharesSecret := by
  intro meets
  obtain ⟨_, _, _, a, b, one, two⟩ := twice meets (one := plain) (two := { plain with udp_ports := some ⟨key 1#u8⟩ })
    (then_ := ⟨0#i64⟩) (after := ⟨0#i64⟩) (limits := few) (ported _ _ rfl) serves_bare few_good room rfl
  have := (udp_key_shown a).symm.trans (udp_key_shown b)
  rw [one.udpHost, two.udpHost] at this
  exact keys_differ this

theorem ownKey_refuted (room : Room (sizesOf idle)) : ¬ NewNetworkMeets ownKey := by
  intro meets
  obtain ⟨_, _, _, a, b, one, two⟩ := twice meets (one := { plain with udp_ports := none })
    (two := { plain with udp_ports := some ⟨key 1#u8⟩ }) (then_ := ⟨0#i64⟩) (after := ⟨0#i64⟩) (limits := idle)
    (fun some => absurd rfl some) serves_bare idle_good room rfl
  have := (udp_key_shown a).symm.trans (udp_key_shown b)
  rw [one.udpHost, two.udpHost] at this
  exact keys_differ this

theorem swapsSecrets_refuted (right : NewNetworkMeets native) (room : Room sizes) : ¬ NewNetworkMeets swapsSecrets := by
  intro meets
  let given : NetConfig := { plain with udp_ports := some ⟨key 1#u8⟩ }
  let swapped : NetConfig := { plain with isn_key := ⟨key 1#u8⟩, udp_ports := some ⟨key 0#u8⟩ }
  obtain ⟨net, built⟩ := network meets false (caps := bareCaps 1500#usize) (config := given) (limits := few)
    (fun _ => rfl) serves_bare few_good room ⟨0#i64⟩
  obtain ⟨_, -, a, one⟩ := started meets built
  have ran : native.build (quiet (bareCaps 1500#usize)) (asked false swapped few) false ⟨0#i64⟩ = ok (.Ok net, false) := built
  obtain ⟨_, -, b, two⟩ := started right ran
  exact keys_differ ((one.isnKey.symm.trans (isn_shown a).symm).trans ((isn_shown b).trans two.isnKey))

/-! ## Another device -/

/-- `driver`, which says that it carries 1500 octets. -/
def boasts {D : Type} (driver : device.Device D) : device.Device D :=
  { driver with capabilities := fun d => do
      let caps ← driver.capabilities d
      ok { caps with max_transmission_unit := 1500#usize } }

/-- Any device is taken as one of 1500 octets. -/
def anyMtu : Makers :=
  { native with build := fun driver b device now => native.build (boasts driver) b device now }

private theorem boasts_quiet (mtu : Usize) : boasts (quiet (bareCaps mtu)) = quiet (bareCaps 1500#usize) := by
  unfold boasts quiet
  simp only [Std.bind_ok]

theorem anyMtu_refuted : ¬ NewNetworkMeets anyMtu := by
  intro meets
  -- A device of 60 octets must be refused.
  obtain ⟨answer, run, right, -⟩ := meets.build R0 M0 (quiet (bareCaps 60#usize)) (asked false plain few) false _ rfl ⟨0#i64⟩
  have told := no_device right (ported _ _ rfl) serves_no_short
  -- One of 1500 may not be, and it is the same run.
  obtain ⟨answer', run', right', -⟩ := meets.build R0 M0 (quiet (bareCaps 1500#usize)) (asked false plain few) false _ rfl ⟨0#i64⟩
  have same := congrArg
    (fun (driver : device.Device Bool) =>
      show Result (Answer (heapOf false R0 M0 (quiet (bareCaps 1500#usize))) × Bool) from
        native.build driver (asked false plain few) false ⟨0#i64⟩)
    ((boasts_quiet 60#usize).trans (boasts_quiet 1500#usize).symm)
  have ran : anyMtu.build (quiet (bareCaps 1500#usize)) (asked false plain few) false ⟨0#i64⟩ = ok (answer, false) :=
    same.symm.trans run
  cases (Prod.mk.inj (Library.ok_inj (ran.symm.trans run'))).1
  subst told
  exact right'.2 serves_bare

/-! ## Another answer -/

/-- What a wrong builder does with the answer of the right one, and the device. -/
abbrev Next := ∀ (D T : Type), device.Device D → core.result.Result T NetError → D → Result (core.result.Result T NetError × D)

/-- The builder that goes on with what `Builder::build` answered. -/
def after (next : Next) : Makers :=
  { native with build := fun driver b device now => do
      let (answer, dev) ← native.build driver b device now
      next _ _ driver answer dev }

def givesBack : Next := fun _ _ driver answer dev => do
  let dev ← driver.release dev
  ok (answer, dev)
def tells (e : NetError) : Next := fun _ _ _ answer dev => ok (match answer with | .Ok on => .Ok on | .Err _ => .Err e, dev)
def refuses : Next := fun _ _ _ _ dev => ok (.Err .Device, dev)

/-- A frame the device holds is given back, though none was taken from it. -/
def changesDevice := after givesBack
/-- Every error is told as the device's. -/
def blamesDevice := after (tells .Device)
/-- Every error is told as the ports'. -/
def blamesPorts := after (tells .NoUdpPorts)
/-- A device that would serve is refused. -/
def refusesDevice := after refuses

/-- Such a builder's answer is what `next` made of one. -/
private theorem after_ran (next : Next) {D : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D}
    {b : Builder acquire R MB} {device : D} {now : time.Instant} {out}
    (ran : (after next).build driver b device now = ok out) : ∃ answer dev, next D _ driver answer dev = ok out := by
  obtain ⟨⟨answer, dev⟩, -, ran⟩ := Library.bind_ok_inv ran
  exact ⟨answer, dev, ran⟩

theorem changesDevice_refuted : ¬ NewNetworkMeets changesDevice := by
  intro meets
  obtain ⟨_, run, _⟩ := meets.build R0 M0 (quiet (bareCaps 1500#usize)) (asked false plain few) false _ rfl ⟨0#i64⟩
  obtain ⟨_, _, ran⟩ := after_ran givesBack run
  obtain ⟨_, back, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj back
  cases Library.ok_inj ran

theorem blamesDevice_refuted : ¬ NewNetworkMeets blamesDevice := by
  intro meets
  obtain ⟨_, run, right, -⟩ := meets.build R0 M0 (quiet (bareCaps 1500#usize))
    (asked false { plain with udp_ports := none } few) false _ rfl ⟨0#i64⟩
  have told := no_ports right fun given => absurd (given (by decide)) (by decide)
  subst told
  obtain ⟨answer, _, ran⟩ := after_ran (tells .Device) run
  cases answer <;> cases Library.ok_inj ran

theorem blamesPorts_refuted : ¬ NewNetworkMeets blamesPorts := by
  intro meets
  obtain ⟨_, run, right, -⟩ := meets.build R0 M0 (quiet (bareCaps 60#usize)) (asked false plain few) false _ rfl ⟨0#i64⟩
  have told := no_device right (ported _ _ rfl) serves_no_short
  subst told
  obtain ⟨answer, _, ran⟩ := after_ran (tells .NoUdpPorts) run
  cases answer <;> cases Library.ok_inj ran

theorem refusesDevice_refuted : ¬ NewNetworkMeets refusesDevice := by
  intro meets
  obtain ⟨_, run, right, -⟩ := meets.build R0 M0 (quiet (bareCaps 1500#usize)) (asked false plain few) false _ rfl ⟨0#i64⟩
  obtain ⟨_, _, ran⟩ := after_ran refuses run
  cases Library.ok_inj ran
  exact right.2 serves_bare

#print axioms atZero_refuted
#print axioms anyPorts_refuted
#print axioms fixedLimit_refuted
#print axioms dropsHardware_refuted
#print axioms anyStation_refuted
#print axioms dropsCookies_refuted
#print axioms sharesSecret_refuted
#print axioms ownKey_refuted
#print axioms swapsSecrets_refuted
#print axioms anyMtu_refuted
#print axioms changesDevice_refuted
#print axioms blamesDevice_refuted
#print axioms blamesPorts_refuted
#print axioms refusesDevice_refuted

end NetAccept
