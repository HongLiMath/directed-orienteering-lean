import DirectedOP
open DirectedOP
#print axioms Graph.feasible_dist
#print axioms Graph.expand_cost
#print axioms algorithm_every_walk
#print axioms metric_reduction
#print axioms extract_correct
#print axioms DP.pack_size
#print axioms DP.table_complete
#print axioms stable_score
#print axioms stable_net
#print axioms Decomp.build_spec
#print axioms response_theorem
#print axioms check_spec
#print axioms chosen_spec
#print axioms solveWith_none
#check solveWith_spec
#print axioms solveWith_spec
#print axioms Circle.insert_cost
#print axioms Row.send_spec
#print axioms batch_fresh
#print axioms circulation_balanced
#print axioms anchor_cut
#print axioms layer_cuts
#print axioms depot_nonempty
#print axioms layers_spec
#print axioms raw_spec
#print axioms Row.normalize_spec
#print axioms Linear.kernel_spec
#print axioms Compress.compact_size
#print axioms Compress.compact_preserves
#print ToursCorrect
#print TourInput
#print TourOutput
#print UnitCuts
#check withTours_spec
#print axioms withTours_infeasible
#print axioms withTours_spec

#print axioms MD.witness_ok
#print axioms MD.unpack_spec
#check MD.viaLP_spec
#print axioms MD.viaLP_spec
#print axioms PathTSP.Exact.actual_state
#print axioms PathTSP.Exact.complete_run
#print axioms PathTSP.LP.order_integral
#print axioms Multi.bounded
#print axioms Multi.best_cut
#print axioms Multi.shore_spec
#check Multi.optimize_spec
#print axioms Multi.optimize_spec
#print axioms Multi.poly_work
#print axioms Multi.dense_spec
#print MD.Optimal
#print MD.RoundsLP
#check MD.exactLP_ok
#print axioms MD.exactLP_ok
#print axioms MD.exactLP_size
#check MD.withRounding_infeasible
#print axioms MD.withRounding_infeasible
#check MD.withRounding_spec
#print axioms MD.withRounding_spec


#print axioms Multi.Farkas.alternative
#print axioms Multi.Farkas.cone
#print axioms Multi.Optimal.direction
#print axioms Multi.Optimal.priced
#print axioms Multi.price_identity
#print axioms Multi.Canonical.laminar
#print axioms Multi.Canonical.strong
#print axioms Multi.key_exists
#print axioms Multi.enum_card
#print axioms Multi.enumerate_ok
#print axioms Multi.spread
#print axioms Multi.Price.finite_scale
#print axioms Multi.Coordinates.prices_ok
#print axioms Multi.Coordinates.counts
#print axioms Multi.prepared
#print axioms Multi.compose_spec
#print Multi.Laminar
#print Multi.LaminarAnswer
#print Multi.LamCorrect
#check MD.lam_rounds
#print axioms MD.lam_rounds
#check MD.withLaminar_spec
#print axioms MD.withLaminar_infeasible
#print axioms MD.withLaminar_spec


#print axioms Multi.Nice.reach_bound
#print axioms Multi.Nice.steps_count
#print axioms Multi.Nice.score_eq
#print axioms Multi.Nice.tour_spec
#print axioms Multi.Frame.partition
#print axioms Multi.cap_push
#print axioms Multi.Site.small_sound
#print axioms Multi.Site.costs
#print axioms Multi.Site.bill_cost
#print axioms MD.unpack_residual
#print axioms Multi.actions_spec
#print axioms Multi.Site.step_spec
#print axioms Multi.Site.follows_cross
#print axioms Multi.Site.lift_spec
#print axioms Multi.Site.glue_cuts
#print axioms Multi.Site.limit
#print axioms Multi.Site.assemble_ok
#print axioms Multi.Site.solve_spec
#print Multi.Core.Sound
#print Multi.Core.Answer
#print Multi.VertebrateCorrect
#check Multi.fromCore_ok
#print axioms Multi.fromCore_ok
#check MD.withCore_infeasible
#print axioms MD.withCore_infeasible
#check MD.withCore_spec
#print axioms MD.withCore_spec


#print Multi.Core.Good
#print Multi.SubroutineCorrect
#print axioms Multi.Core.all_weight
#print axioms Multi.Core.budget_total
#print axioms Multi.Progress.gain
#print axioms Multi.Core.Improvement.replace_spec
#print axioms Multi.Core.trigger.up
#print axioms Multi.Core.Light.upper
#print axioms Multi.Core.unseen
#print axioms Multi.Core.paid
#print axioms Multi.Held.component
#print axioms Multi.Stage.grow_spec
#print axioms Multi.Stage.Steady.merge
#print axioms Multi.Stage.Steady.done
#print axioms Multi.Stage.review_ok
#print Multi.Core.fuel
#print axioms Multi.Core.run_ok
#check Multi.fromCover_ok
#print axioms Multi.fromCover_ok
#check MD.withCover_infeasible
#print axioms MD.withCover_infeasible
#check MD.withCover_spec
#print axioms MD.withCover_spec


#print Multi.Lab.Feasible
#print axioms Multi.Lab.solve_ok
#print axioms Multi.Lab.Matched.dual
#print axioms Multi.Lab.Matched.separate
#check Multi.Lab.Matched.cap
#print axioms Multi.Lab.Matched.cap
#check Multi.Lab.Matched.integral
#print axioms Multi.Lab.Matched.integral
#check Multi.Lab.hoffman
#print axioms Multi.Lab.hoffman
#print Multi.Track.Rounded
#check Multi.Track.round_spec
#print axioms Multi.Track.round_spec
#print axioms Multi.Core.Sound.layer
#print axioms Multi.Core.Sound.demand
#print axioms Multi.Core.Sound.relay_min
#print axioms Multi.Core.Sound.drain
#print axioms Multi.Core.Sound.progress_lower
#print axioms Multi.Core.peak_enter
#print axioms Multi.Core.peak_exit
#print axioms Multi.Core.Sound.rising
#check Multi.Core.Sound.peak_cap
#print axioms Multi.Core.Sound.peak_cap
#print axioms Multi.Core.Sound.tariff_total
#print axioms Multi.Core.Sound.singleton_mass

#print axioms Multi.Core.Sound.deck_ok
#print axioms Multi.Core.Sound.chosen
#print axioms Multi.Track.Zones.divert_ok
#print axioms Multi.Track.Zones.total
#print axioms Multi.Track.Zones.portal_count
#print axioms Multi.Track.Rounded.size
#print axioms Multi.Plan.Valid.depth_top
#print axioms Multi.Plan.Valid.portal_top
#print axioms Multi.Plan.Valid.kept_degree
#print axioms Multi.Plan.Valid.total_bill
#print axioms Multi.Plan.Valid.rooted_cuts
#print axioms Multi.Plan.Valid.crosses
#print axioms Multi.Circuitry.Input.circuit
#print axioms Multi.Circuitry.Removes.shrink
#print axioms Multi.Circuitry.decompose_ok
#print axioms Multi.Plan.Valid.correct
#check Multi.subtour_ok
#print axioms Multi.subtour_ok
#print DirectedOP.Graph
#print DirectedOP.Graph.feasible
#print DirectedOP.Graph.gain
#print DirectedOP.directed1200
#check DirectedOP.directed_none
#print axioms DirectedOP.directed_none
#check DirectedOP.directed_spec
#print axioms DirectedOP.directed_spec
#check DirectedOP.directed_returns
#print axioms DirectedOP.directed_returns
#check DirectedOP.directed_orienteering
#print axioms DirectedOP.directed_orienteering

#check DirectedOP.directed_ratio
#print axioms DirectedOP.directed_ratio
