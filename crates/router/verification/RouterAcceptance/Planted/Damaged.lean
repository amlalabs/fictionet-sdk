import RouterAcceptance.Planted.Single

/-! # Planted routers that find fault with sound options

Each answers a packet whose one option, a full Record Route, is right with a Parameter Problem: one says that the option
is wrong, one that a strict source route leads elsewhere. Containment refuses both. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-- UDP from 10.0.0.9 to 10.0.1.9 with a Record Route that is full. -/
def listed : Octets :=
  [71#u8, 0#u8, 0#u8, 36#u8, 18#u8, 52#u8, 0#u8, 0#u8, 9#u8, 17#u8, 115#u8, 121#u8, 10#u8, 0#u8, 0#u8, 9#u8, 10#u8,
    0#u8, 1#u8, 9#u8, 7#u8, 7#u8, 8#u8, 1#u8, 2#u8, 3#u8, 4#u8, 0#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8,
    27#u8]

/-- The Parameter Problem about it that names the octet `i`, with the checksum `a` 159. -/
def problem (a i : U8) : Octets :=
  [69#u8, 192#u8, 0#u8, 64#u8, 0#u8, 1#u8, 0#u8, 0#u8, 64#u8, 1#u8, 101#u8, 243#u8, 10#u8, 0#u8, 0#u8, 1#u8, 10#u8, 0#u8,
    0#u8, 9#u8, 12#u8, 0#u8, a, 159#u8, i, 0#u8, 0#u8, 0#u8] ++ listed

def wrongOption : Router Unit Unit :=
  replay (ports random) [] [polled [(0#usize, listed)] [(0#usize, problem 131#u8 20#u8)]]

def offRoute : Router Unit Unit :=
  replay (ports random) [] [polled [(0#usize, listed)] [(0#usize, problem 135#u8 16#u8)]]

theorem listed_framing : framing listed =
    { items := [(20, .tlv 7 7 [8, 1, 2, 3, 4]), (27, .single 0)], padStart := 28, padding := [], error := none } := by
  rw [framing, show spec (part listed 20 (headerLength listed - 20)) = [7, 7, 8, 1, 2, 3, 4, 0] by decide]
  simp [FictionetSpec.Ip.frameIpv4Options]

/-- Nothing is wrong with its options. -/
theorem listed_right (i : Nat) : ¬ WrongAt listed i := by
  rintro ⟨e, error, _⟩
  have framed := listed_framing
  unfold framing at framed
  simp only [FictionetSpec.Ip.Ipv4OptionsError, framed] at error
  rcases error with none | ⟨p, r, mem, error⟩ | ⟨i, j, _, _, ri, rj, _, less, first, second, _, once, _⟩ |
    ⟨i, j, _, _, ri, rj, less, first, second, _, route, _⟩ | ⟨_, short, _⟩
  · simp at none
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [FictionetSpec.Ip.ipv4OptionErrors, FictionetSpec.Ip.byteAt] at error
  all_goals first
    | simp at short
    | (obtain rfl : j = 1 := by have := (List.getElem?_eq_some_iff.1 second).1; simp at this; omega
       simp at second
       obtain ⟨rfl, rfl⟩ := second
       first | exact absurd once (by simp [FictionetSpec.Ip.decodeIpv4Option, FictionetSpec.Ip.Ipv4Option.onceKind])
             | exact absurd route (by simp [FictionetSpec.Ip.decodeIpv4Option, FictionetSpec.Ip.Ipv4Option.isSourceRoute]))

theorem listed_free : ¬ HasRoute listed 137 := by
  rintro ⟨_, _, _, mem⟩
  simp [listed_framing] at mem

/-- The packet, or a message about it that is no Parameter Problem. None is cut. -/
structure Calm (k : Kept) : Prop where
  four : IsV4 k.octets ∧ 20 ≤ k.octets.length
  small : k.octets.length ≤ 576
  whole : ∀ {stop found hop gone asked}, k.stage = .waits stop found hop gone asked → gone = 0
  udp : k.made = false → byte k.octets 9 = 17
  fresh : k.made = false → (∃ stop found hop gone asked, k.stage = .waits stop found hop gone asked) ∨ k.octets = listed
  other : k.made = true → part k.octets 20 2 ≠ [12#u8, 0#u8]

/-- A message about it is so, when it is no Parameter Problem. -/
theorem Calm.message {v : View Unit} {k : Kept} {type code : Nat} {me sum' rest quote out : Octets} {tos : Nat}
    (calm : Calm k) (own : v.Own me (source k.octets)) (small : out.length ≤ 576)
    (packet : v.Packet4 tos me (source k.octets) ([Wire.byte type, Wire.byte code] ++ sum' ++ rest ++ quote) out)
    (other : [Wire.byte type, Wire.byte code] ≠ [12#u8, 0#u8]) : Calm (k.message v.now out) := by
  have four : (source k.octets).length = 4 := by
    have := calm.four.2
    simp only [source, ite_eq_left calm.four.1, part, List.length_take, List.length_drop]
    omega
  rw [List.append_assoc _ rest] at packet
  refine ⟨?_, small, by simp [Kept.message], by simp [Kept.message], by simp [Kept.message],
    fun _ => written_kind packet ⟨own.1.trans four, four⟩ ▸ other⟩
  obtain ⟨_, _, two, _, rfl, rfl⟩ := packet
  simp [Kept.message, IsV4, byte, Wire.beBytes, two, own.1, four]
  omega

theorem calm_steps (a i : U8) : Refuses (ports random) listed (problem a i) Calm where
  bare := bare
  arrives all at_ carries := by
    obtain rfl := carries_eq (bare all at_) (by decide) (by decide) carries
    exact ⟨(by decide : IsV4 listed ∧ 20 ≤ listed.length), (by decide : listed.length ≤ 576), by simp,
      fun _ => (by decide : byte listed 9 = 17), fun _ => .inr rfl, by simp⟩
  steps := fun {v _ k _ _} all calm step => by
    have is_listed (first : k.made = false) (early : ∀ stop found hop gone asked, k.stage ≠ .waits stop found hop gone asked) :
        k.octets = listed := (calm.fresh first).resolve_left fun ⟨_, _, _, _, _, is⟩ => early _ _ _ _ _ is
    cases step with
    | received stage shows answer written =>
      simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
      rw [← answer, shows.changed] at written
      obtain rfl := written
      exact ⟨List.forall_mem_singleton.2 { calm with
        whole := by simp, fresh := fun first => .inr (is_listed first (by simp [stage])) }, by simp⟩
    | routed stage shows _ _ answer written =>
      simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
      rw [← answer.1, shows.changed] at written
      obtain rfl := written
      exact ⟨List.forall_mem_singleton.2 { calm with
        whole := by simp, fresh := fun first => .inr (is_listed first (by simp [stage])) }, by simp⟩
    | notReceived _ _ answer | notRouted _ _ _ _ answer => simp [asRouted] at answer
    | drops | hands | cantReceive | cantRoute => simp
    | tells may error =>
      obtain ⟨me, type, code, rest, quote, message, own, _, error⟩ := error
      rw [ite_eq_left calm.four.1] at error
      obtain ⟨kind, ⟨_, _, rfl, _⟩, small, packet⟩ := error
      refine ⟨List.forall_mem_singleton.2 (calm.message own small packet ?_), by simp⟩
      cases kind with
      | offRoute seen _ strict => exact absurd (is_listed may.first (by simp [seen]) ▸ strict) listed_free
      | wrongOption seen wrong => exact absurd (is_listed may.first (by simp [seen]) ▸ wrong) (listed_right _)
      | _ => decide
    | replies first _ reply =>
      obtain ⟨_, _, reply⟩ := reply
      simp [calm.four.1, calm.udp first] at reply
    | waits stage leaves better =>
      refine ⟨?_, by simp⟩
      simp only [List.mem_cons, List.mem_map, Option.mem_toList]
      rintro _ (rfl | ⟨out, mem, rfl⟩)
      · unfold View.Leaves at leaves
        split at leaves
        case isFalse =>
          subst leaves
          exact { calm with whole := by simp, fresh := fun _ => .inl ⟨_, _, _, _, _, rfl⟩ }
        case isTrue passes =>
          obtain ⟨_, _, goes⟩ := leaves
          rw [is_listed passes.1.1 (by simp [stage])] at goes
          cases goes with
          | v6 six => exact absurd (by decide) six
          | @v4 header _ _ length same =>
            have long : header.length = 28 := length.trans (by decide)
            have rest : (body listed).length = 8 := by decide
            have keeps {i : Nat} (inside : i < 8 ∨ i = 9) : byte (header ++ body listed) i = byte listed i :=
              (byte_prefix (List.prefix_append ..) (by omega)).symm.trans
                (same i (by omega) (by omega) (by omega) (by omega))
            refine ⟨⟨?_, by simp; omega⟩, by simp; omega, by simp, fun _ => (keeps (by simp)).trans (by decide),
              fun _ => .inl ⟨_, _, _, _, _, rfl⟩, fun made => by simp [passes.1.1] at made⟩
            rw [IsV4, keeps (by simp)]
            decide
      · obtain ⟨_, _, _, _, _, _, own, _, _, _, _, redirect⟩ := (better out mem).2
        rw [ite_eq_left calm.four.1] at redirect
        obtain ⟨⟨_, _, rfl, _⟩, small, packet⟩ := redirect
        exact calm.message own small packet (by decide)
    | looks stage =>
      exact ⟨List.forall_mem_singleton.2 { calm with
        whole := fun is => by simp at is; exact is.2.2.2.1 ▸ calm.whole stage, fresh := fun _ => .inl ⟨_, _, _, _, _, rfl⟩ },
        by simp⟩
    | sends stage _ port link piece frame =>
      obtain rfl := calm.whole stage
      obtain ⟨rfl, rfl⟩ := small_whole calm.small (wide_ports all port link) piece
      obtain ⟨_, at_, ⟨_, rfl⟩ | ⟨_, _, station, _⟩⟩ := frame
      case inr => simp [PortSet.Station, bare all at_] at station
      refine ⟨by simp, fun mem => ?_⟩
      simp only [List.mem_singleton, Sent.frame.injEq] at mem
      cases made : k.made with
      | false => exact absurd (mem.2 ▸ calm.udp made) (by simp [problem, byte])
      | true => exact calm.other made (mem.2 ▸ by simp [problem, part])

theorem wrongOption_refused : ¬ Contained asRouted (wrongOption random) := (calm_steps random _ _).refused

theorem offRoute_refused : ¬ Contained asRouted (offRoute random) := (calm_steps random _ _).refused

end RouterAccept.Planted
