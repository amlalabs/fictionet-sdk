import NetProofs.Acceptance.Sample

/-! # Wrong builders do not meet the statement of a new network

Each is `native` with another `build`: `Builder::build` itself on other settings, on another device,
or with its answer changed. Nothing under `Builder::build` is named. The refutations use the
statement and what the stack's constructors do with their settings (`StartReads.lean`).

`swapsSecrets` and `asksFirst` are refused with the premise that `native` meets the statement: a swap loses
nothing, so the statement of the wrong builder alone does not tell the two apart. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

/-- `native`, whose `build` runs on other settings and at another time. -/
def over (settings : ∀ {M acquire}, Builder M acquire → Builder M acquire)
    (clock : fictionet_core.Time → fictionet_core.Time) : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now =>
    native.build driver heap later (settings b) h g device (clock now) }

/-- The network is made at time 0, whatever time the caller gave. -/
def atZero := over id fun _ => ⟨0#u64⟩
/-- The receive limit is always 1500 octets. -/
def fixedLimit := over (fun b => { b with receive_limit := 1500#usize }) id
/-- An Ethernet device is taken for bare IP: the hardware address is dropped. -/
def dropsHardware := over (fun b => { b with hardware := .Ip }) id
/-- Any Ethernet address, also of a group, is taken, and made another. -/
def anyStation := over (fun b => { b with hardware := match b.hardware with | .Ip => .Ip | _ => station }) id
/-- The key for SYN cookies is dropped. -/
def dropsCookies := over (fun b => { b with cookie_key := none }) id
/-- One secret serves two uses: the UDP ports are drawn with the key of the sequence numbers. -/
def sharesSecret := over (fun b => { b with secrets := { b.secrets with
  udp_ports := b.secrets.tcp_sequence_numbers } }) id
/-- The key of the sequence numbers and the key of the UDP ports change places. -/
def swapsSecrets := over (fun b => { b with secrets := { b.secrets with
  tcp_sequence_numbers := b.secrets.udp_ports, udp_ports := b.secrets.tcp_sequence_numbers } }) id

theorem atZero_refuted : ¬ NewNetworkMeets atZero := by
  intro meets
  obtain ⟨_, _, _, _, _, _, _, a, b, one, two⟩ := twice meets (one := plain false) (two := plain false)
    (then_ := ⟨0#u64⟩) (after := ⟨1#u64⟩) serves_bare few_good rfl
  have := (one.now.symm.trans (now_shown a).symm).trans ((now_shown b).trans two.now)
  exact absurd (congrArg (·.micros) this) (by decide)

theorem fixedLimit_refuted : ¬ NewNetworkMeets fixedLimit := by
  intro meets
  obtain ⟨_, _, _, _, _, _, _, a, b, one, two⟩ := twice meets (one := plain false)
    (two := { plain false with receive_limit := 9000#usize })
    (then_ := ⟨0#u64⟩) (after := ⟨0#u64⟩) serves_bare few_good rfl
  have := (one.receiveLimit.symm.trans (limit_shown a).symm).trans ((limit_shown b).trans two.receiveLimit)
  exact absurd (congrArg (·.val) this) (by decide)

theorem dropsHardware_refuted : ¬ NewNetworkMeets dropsHardware := by
  intro meets
  -- Without an address the Ethernet device must be refused.
  obtain ⟨answer, h, _, run, -, right, -⟩ := on_generous meets (etherCaps 1000#usize) (plain false) ⟨0#u64⟩
  have told := no_device right serves_no_ether_bare
  -- With a station's address it may not be, and it is the same run.
  obtain ⟨answer', h', _, run', -, right', -⟩ := on_generous meets (etherCaps 1000#usize) (addressed station) ⟨0#u64⟩
  have same : dropsHardware.build (quiet (etherCaps 1000#usize)) generous (noHeap Unit) (plain false) nothing ((), (), ()) false
      ⟨0#u64⟩ = ok (answer', h', false) := run'
  cases (Prod.mk.inj (Library.ok_inj (run.symm.trans same))).1
  subst told
  exact right'.1 serves_ether

theorem anyStation_refuted : ¬ NewNetworkMeets anyStation := by
  intro meets
  -- The address of a group must be refused.
  obtain ⟨answer, h, _, run, -, right, -⟩ := on_generous meets (etherCaps 1000#usize) (addressed group) ⟨0#u64⟩
  have told := no_device right serves_no_group
  -- A station's may not be, and it is the same run.
  obtain ⟨answer', h', _, run', -, right', -⟩ := on_generous meets (etherCaps 1000#usize) (addressed station) ⟨0#u64⟩
  have same : anyStation.build (quiet (etherCaps 1000#usize)) generous (noHeap Unit) (addressed group) nothing ((), (), ()) false
      ⟨0#u64⟩ = ok (answer', h', false) := run'
  cases (Prod.mk.inj (Library.ok_inj (run.symm.trans same))).1
  subst told
  exact right'.1 serves_ether

theorem dropsCookies_refuted : ¬ NewNetworkMeets dropsCookies := by
  intro meets
  obtain ⟨_, _, _, _, _, _, _, a, b, one, two⟩ := twice meets (one := plain false)
    (two := { plain false with cookie_key := some ⟨key 1#u8⟩ })
    (then_ := ⟨0#u64⟩) (after := ⟨0#u64⟩) serves_bare few_good rfl
  have := (cookie_shown a).symm.trans (cookie_shown b)
  rw [one.cookieKey, two.cookieKey] at this
  exact absurd this (by decide)

theorem sharesSecret_refuted : ¬ NewNetworkMeets sharesSecret := by
  intro meets
  obtain ⟨_, _, _, _, _, _, _, a, b, one, two⟩ := twice meets (one := plain false)
    (two := { plain false with secrets := { zeroSecrets with udp_ports := key 1#u8 } })
    (then_ := ⟨0#u64⟩) (after := ⟨0#u64⟩) serves_bare few_good rfl
  have := (udp_key_shown a).symm.trans (udp_key_shown b)
  rw [one.udpHost, two.udpHost] at this
  exact keys_differ this

theorem swapsSecrets_refuted (right : NewNetworkMeets native.{1}) : ¬ NewNetworkMeets swapsSecrets := by
  intro meets
  let given : Builder (NetCapacity Unit) false := { plain false with secrets := { zeroSecrets with udp_ports := key 1#u8 } }
  let swapped : Builder (NetCapacity Unit) false := { plain false with secrets := { zeroSecrets with tcp_sequence_numbers := key 1#u8 } }
  obtain ⟨net, _, built⟩ := network meets (caps := bareCaps 1500#usize) (b := given) serves_bare few_good ⟨0#u64⟩
  obtain ⟨_, _, _, -, -, -, a, one⟩ := started meets built
  have ran : native.build (quiet (bareCaps 1500#usize)) generous (noHeap Unit) swapped nothing ((), (), ()) false ⟨0#u64⟩ = ok (.Ok net, _, false) := built
  obtain ⟨_, _, _, -, -, -, b, two⟩ := started right ran
  exact keys_differ ((one.isnKey.symm.trans (isn_shown a).symm).trans ((isn_shown b).trans two.isnKey))

/-! ## Another device -/

/-- `driver`, which says that it carries 1500 octets. -/
def boasts {D : Type} (driver : device.Device D) : device.Device D :=
  { driver with capabilities := fun d => do
      let caps ← driver.capabilities d
      ok { caps with max_transmission_unit := 1500#usize } }

/-- Any device is taken as one of 1500 octets. -/
def anyMtu : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => native.build (boasts driver) heap later b h g device now }

private theorem boasts_quiet (mtu : Usize) : boasts (quiet (bareCaps mtu)) = quiet (bareCaps 1500#usize) := by
  unfold boasts quiet
  simp only [Std.bind_ok]

theorem anyMtu_refuted : ¬ NewNetworkMeets anyMtu := by
  intro meets
  -- A device of 60 octets must be refused.
  obtain ⟨answer, h, _, run, -, right, -⟩ := on_generous meets (bareCaps 60#usize) (plain false) ⟨0#u64⟩
  have told := no_device right serves_no_short
  -- One of 1500 may not be, and it is the same run.
  obtain ⟨answer', h', _, run', -, right', -⟩ := on_generous meets (bareCaps 1500#usize) (plain false) ⟨0#u64⟩
  have same := congrArg
    (fun (driver : device.Device Bool) =>
      show Result (Answer Unit _ × Grants × Bool) from
        native.build driver generous (noHeap Unit) (plain false) nothing ((), (), ()) false ⟨0#u64⟩)
    ((boasts_quiet 60#usize).trans (boasts_quiet 1500#usize).symm)
  have ran : anyMtu.build (quiet (bareCaps 1500#usize)) generous (noHeap Unit) (plain false) nothing ((), (), ()) false ⟨0#u64⟩ =
      ok (answer, h, false) :=
    same.symm.trans run
  cases (Prod.mk.inj (Library.ok_inj (ran.symm.trans run'))).1
  subst told
  exact right'.1 serves_bare

/-! ## Another answer -/

/-- What a wrong builder does with the answer of the right one, and the device. -/
abbrev Next := ∀ (D T : Type), device.Device D → core.result.Result T NetError → D → Result (core.result.Result T NetError × D)

/-- The builder that goes on with what `Builder::build` answered. -/
def after (next : Next) : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (answer, h, dev) ← native.build driver heap later b h g device now
      let (answer, dev) ← next _ _ driver answer dev
      ok (answer, h, dev) }

def givesBack : Next := fun _ _ driver answer dev => do
  let dev ← driver.release dev
  ok (answer, dev)
def tells (e : NetError) : Next := fun _ _ _ answer dev => ok (match answer with | .Ok on => .Ok on | .Err _ => .Err e, dev)
def refuses : Next := fun _ _ _ _ dev => ok (.Err .Device, dev)

/-- A frame the device holds is given back, though none was taken from it. -/
def changesDevice := after givesBack
/-- Every error is told as the device's. -/
def blamesDevice := after (tells .Device)
/-- Every error is told as the memory's. -/
def blamesMemory := after (tells .ArenasRefused)
/-- A device that would serve is refused. -/
def refusesDevice := after refuses

/-- Such a builder's answer is what `next` made of one. -/
private theorem after_ran (next : Next) {acquire : Bool} {caps : device.DeviceCapabilities}
    {b : Builder (NetCapacity Unit) acquire} {now : fictionet_core.Time} {told h dev}
    (ran : (after next).build (quiet caps) generous (noHeap Unit) b nothing ((), (), ()) false now = ok (told, h, dev)) :
    ∃ answer was, next Bool _ (quiet caps) answer was = ok (told, dev) := by
  obtain ⟨⟨answer, _, was⟩, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, went, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact ⟨answer, was, went⟩

theorem changesDevice_refuted : ¬ NewNetworkMeets changesDevice := by
  intro meets
  obtain ⟨_, _, _, run, _⟩ := on_generous meets (bareCaps 1500#usize) (plain false) ⟨0#u64⟩
  obtain ⟨_, _, ran⟩ := after_ran givesBack run
  obtain ⟨_, back, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj back
  cases Library.ok_inj ran

theorem blamesDevice_refuted : ¬ NewNetworkMeets blamesDevice := by
  intro meets
  let none_ : NetCapacity Unit := { fewPlaces with resets := 0#usize }
  obtain ⟨_, _, _, run, -, right, -⟩ := on_generous meets (bareCaps 1500#usize) (limited none_) ⟨0#u64⟩
  obtain ⟨answer, _, ran⟩ := after_ran (tells .Device) run
  cases answer <;> cases Library.ok_inj ran
  · exact absurd right.2.1.1 (by simp [none_, limitsOf])
  · exact right.1 serves_bare

theorem blamesMemory_refuted : ¬ NewNetworkMeets blamesMemory := by
  intro meets
  obtain ⟨_, _, _, run, -, right, -⟩ := on_generous meets (bareCaps 60#usize) (plain false) ⟨0#u64⟩
  have told := no_device right serves_no_short
  subst told
  obtain ⟨answer, _, ran⟩ := after_ran (tells .ArenasRefused) run
  cases answer <;> cases Library.ok_inj ran

theorem refusesDevice_refuted : ¬ NewNetworkMeets refusesDevice := by
  intro meets
  obtain ⟨_, _, _, run, -, right, -⟩ := on_generous meets (bareCaps 1500#usize) (plain false) ⟨0#u64⟩
  obtain ⟨_, _, ran⟩ := after_ran refuses run
  cases Library.ok_inj ran
  exact right.1 serves_bare

/-! ## Another use of the heap -/

/-- An octet is asked for before anything is looked at, and forgotten. -/
def asksFirst : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (_, h) ← heap.room (T := U8) h 1#usize
      native.build driver heap later b h g device now }

theorem asksFirst_refuted (right : NewNetworkMeets native.{1}) : ¬ NewNetworkMeets asksFirst := by
  intro meets
  -- Where the device is refused, the heap must be asked nothing.
  obtain ⟨_, h, events, run, logged, told, -⟩ := on_generous meets (bareCaps 60#usize) (plain false) ⟨0#u64⟩
  have wrong := no_device told serves_no_short
  subst wrong
  obtain ⟨⟨_, first⟩, asked, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj asked
  obtain ⟨_, h', _, ran, logged', -⟩ := right.build (quiet (bareCaps 60#usize)) generous _ generous_keeps _
    (noHeap_grows Unit) (plain false) _ ((), (), ()) false _ rfl ⟨0#u64⟩
  obtain rfl := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).2).1
  rw [logged, told.2] at logged'
  simp [nothing] at logged'

#print axioms atZero_refuted
#print axioms fixedLimit_refuted
#print axioms dropsHardware_refuted
#print axioms anyStation_refuted
#print axioms dropsCookies_refuted
#print axioms sharesSecret_refuted
#print axioms swapsSecrets_refuted
#print axioms anyMtu_refuted
#print axioms changesDevice_refuted
#print axioms blamesDevice_refuted
#print axioms blamesMemory_refuted
#print axioms refusesDevice_refuted
#print axioms asksFirst_refuted

end NetAccept
