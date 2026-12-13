import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true

#print axioms Rainbow.Long.listed
#print axioms Rainbow.Long.overflow
#print axioms Rainbow.Long.paid
#print axioms Rainbow.Long.anchor
#print axioms Rainbow.Cascade.zeroCharge
#print axioms Rainbow.Cascade.avoid
#print axioms Rainbow.Cascade.bank
#print axioms Rainbow.Cascade.payments
#print axioms Rainbow.Long.compareAt
#print axioms Rainbow.Long.excluded
#print axioms Rainbow.criticalSplit
#print axioms Rainbow.Nested.Few.add
#print axioms Rainbow.Nested.Few.imp
#print axioms Rainbow.Nested.Few.bound
#print axioms Rainbow.Nested.Few.swap
#print axioms Rainbow.Nested.rows
#print axioms Rainbow.Nested.MapCap.rest
#print axioms Rainbow.Nested.liftPairs
#print axioms Rainbow.Nested.mentionsSum
#print axioms Rainbow.Nested.mutualCost
#print axioms Rainbow.mem_pairs
#print axioms Rainbow.mem_nbr
#print axioms Rainbow.mass_mono
#print axioms Rainbow.Caps.sub
#print axioms Rainbow.mass_sum
#print axioms Rainbow.mass_le
#print axioms Rainbow.mass_bound
#print axioms Rainbow.mass_rows
#print axioms Rainbow.across
#print axioms Rainbow.degree_bound
#print axioms Rainbow.mass_drop
#print axioms Rainbow.remove_loss
#print axioms Rainbow.deletionLeast
#print axioms Rainbow.clearing
#print axioms Rainbow.clearUpper
#print axioms Rainbow.Long.Gate.cut
#print axioms Rainbow.Long.blockCost
#print axioms Rainbow.Long.bounded
#print axioms Rainbow.Long.push
#print axioms Rainbow.Long.direct
#print axioms Rainbow.Long.fixedRanks
#print axioms Rainbow.double_bound
#print axioms Rainbow.targets_cover
#print axioms Rainbow.ascending_size
#print axioms Rainbow.fillOutside
#print axioms Rainbow.Long.factorMin
#print axioms Rainbow.Long.force
#print axioms Rainbow.Nested.byRow
#print axioms Rainbow.Nested.Few.weaken
#print axioms Rainbow.Nested.repeatCost
#print axioms Rainbow.sparse_lists
#print axioms Rainbow.bridge_bad
#print axioms Rainbow.ChainRate.three_colours
#print axioms Rainbow.Long.extendTo
#print axioms Rainbow.Long.plainExtend
#print axioms Rainbow.Long.terminal
#print axioms Rainbow.Long.firstFailure
#print axioms Rainbow.Long.profile
#print axioms Rainbow.Long.Profile.gate
#print axioms Rainbow.Long.Profile.hit
#print axioms Rainbow.Long.Profile.positive
#print axioms Rainbow.Long.centralFan
#print axioms Rainbow.Long.hierarchy
#print axioms Rainbow.Cascade.stock
#print axioms Rainbow.Cascade.payCore
#print axioms Rainbow.Cascade.front_le
#print axioms Rainbow.Cascade.indexSet
#print axioms Rainbow.Cascade.Live.flip
#print axioms Rainbow.Cascade.baseSize
#print axioms Rainbow.Cascade.centre
#print axioms Rainbow.Nested.flip
#print axioms Rainbow.Nested.esym
#print axioms Rainbow.Nested.keep
#print axioms Rainbow.Nested.mass_step
#print axioms Rainbow.Nested.initial
#print axioms Rainbow.spanPos
#print axioms Rainbow.intervalLaw
#print axioms Rainbow.Long.front
#print axioms Rainbow.Long.label
#print axioms Rainbow.Long.Inside.copy
#print axioms Rainbow.Long.Run.sub
#print axioms Rainbow.Long.copy
#print axioms Rainbow.Cascade.addPoint
#print axioms Rainbow.Cascade.build
#print axioms Rainbow.Cascade.rows
#print axioms Rainbow.Cascade.batch
#print axioms Rainbow.Cascade.openBank
#print axioms Rainbow.Long.singletonMap
#print axioms Rainbow.Long.matched
#print axioms Rainbow.Long.surround
#print axioms Rainbow.Long.strongWidth
#print axioms Rainbow.Long.margin
#print axioms Rainbow.Long.selectIndex
#print axioms Rainbow.Long.conflict
#print axioms Rainbow.Long.populations
#print axioms Rainbow.Long.twoArms
#print axioms Rainbow.Long.evenPop
#print axioms Rainbow.assignEdges
#print axioms Rainbow.upper_half
#print axioms Rainbow.any_budget
#print axioms Rainbow.Long.nearRaise
#print axioms Rainbow.Long.top
#print axioms Rainbow.Long.rangeIndex
#print axioms Rainbow.Long.barrier
#print axioms Rainbow.Long.blockRaise
#print axioms Rainbow.Long.tie
#print axioms Rainbow.Long.protectedIndices
#print axioms Rainbow.Cascade.universal
#print axioms Rainbow.Cascade.upper
#print axioms Rainbow.Cascade.vanishing
#print axioms Rainbow.Cascade.eight
#print axioms Rainbow.Cascade.ten
#print axioms Rainbow.Long.register
#print axioms Rainbow.Long.Cheap.rest
#print axioms Rainbow.Long.thin
#print axioms Rainbow.Long.Gate.eq
#print axioms Rainbow.Long.fan
#print axioms Rainbow.Long.bottleneck
#print axioms Rainbow.Long.limited
#print axioms Rainbow.Long.places
#print axioms Rainbow.Long.fundAll
#print axioms Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.star
#print axioms Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.base
#print axioms Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.least
#print axioms Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.stars
#print axioms Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.on_set
#print axioms Rainbow.realize
#print axioms Rainbow.Cuts.packets_commute
#print axioms Rainbow.Cuts.with_ready
#print axioms Rainbow.Nested.bill_next
#print axioms Rainbow.Long.units
#print axioms Rainbow.Long.safe6
#print axioms Rainbow.Long.outside6
#print axioms Rainbow.Long.rowBound
#print axioms Rainbow.Long.crowd
#print axioms Rainbow.Long.tallCost
#print axioms Rainbow.Long.Run.ends
#print axioms Rainbow.Long.Run.count
#print axioms Rainbow.Long.single
#print axioms Rainbow.Long.Run.join
#print axioms Rainbow.Long.Run.reverse
#print axioms Rainbow.Long.Clear.reverse
#print axioms Rainbow.Long.Clear.join
#print axioms Rainbow.Long.clearOne
#print axioms Rainbow.Long.Port.reverse
#print axioms Rainbow.Long.scaleMono
#print axioms Rainbow.Long.pairEqual
#print axioms Rainbow.Long.pairMono
#print axioms Rainbow.Long.oneTwo
#print axioms Rainbow.Long.pairThree
#print axioms Rainbow.Long.threeFour
#print axioms Rainbow.Long.cubeFour
#print axioms Rainbow.Long.raiseCap
#print axioms Rainbow.Long.cutpos
#print axioms Rainbow.Long.amountPos
#print axioms Rainbow.Long.amountLe
#print axioms Rainbow.Long.amountLast
#print axioms Rainbow.Long.unionSmall
#print axioms Rainbow.Long.bigRows
#print axioms Rainbow.Long.scan
#print axioms Rainbow.upperThreshold
#print axioms Rainbow.chooseRatio
#print axioms Rainbow.lowerThreshold
#print axioms Rainbow.paired
#print axioms Rainbow.everyDepth
#print axioms Rainbow.strictSeparation
#print axioms Rainbow.Cuts.auxiliary
#print axioms Rainbow.Cuts.fullPlan
#print axioms Rainbow.Cuts.extendPlan
#print axioms Rainbow.triangleOfCopy
#print axioms Rainbow.leastThreshold
#print axioms Rainbow.Cascade.targets
#print axioms Rainbow.Long.shade
#print axioms Rainbow.Long.leaf
#print axioms Rainbow.Long.firm
#print axioms Rainbow.Long.twoSteps
#print axioms Rainbow.Cascade.Live.charge
#print axioms Rainbow.Cascade.Live.locked
#print axioms Rainbow.Cascade.forbidden
#print axioms Rainbow.Cascade.chooseWidths
#print axioms Rainbow.Cascade.payLock
#print axioms Rainbow.Cascade.allocate
#print axioms Rainbow.Long.SparseSide.cut
#print axioms Rainbow.Long.reflected
#print axioms Rainbow.Long.window
#print axioms Rainbow.stretchPos
#print axioms Rainbow.inflationPos
#print axioms Rainbow.entryPos
#print axioms Rainbow.lossPos
#print axioms Rainbow.squareAbove
#print axioms Rainbow.selectScale
#print axioms Rainbow.simultaneous
#print axioms Rainbow.windowLaw
#print axioms Rainbow.splitPair

#check Rainbow.mass
#check Rainbow.Matches
#check Rainbow.Graph.Copy
#check Rainbow.Graph.Universal
#check Rainbow.ChainRate.loose
#check Rainbow.Long.Inside
#check Rainbow.Possible
#check Rainbow.deletion
#check Rainbow.threshold
#check Rainbow.Long.budget
#check Rainbow.Long.allowance
#check Rainbow.Long.scale
#check Rainbow.Long.amount
#check Rainbow.Long.coefficient
#check Rainbow.Long.factor
#check Rainbow.span
#check Rainbow.entry
#check Rainbow.loss
#check Rainbow.Cascade.power
#check Rainbow.Cascade.targets
#check Rainbow.Long.ReadyAt
#check Rainbow.Long.Port
#check Rainbow.Long.Short
#check Rainbow.Long.profile
#check Rainbow.Long.Profile.gate
#check Rainbow.Long.nearRaise
#check Rainbow.Long.blockRaise
#check Rainbow.Long.protectedIndices
#check Rainbow.Long.rowBound
#check Rainbow.Long.anchor
#check Rainbow.Long.matched
#check Rainbow.Long.conflict
#check Rainbow.Long.populations
#check Rainbow.Long.evenPop
#check Rainbow.Long.hierarchy
#check Rainbow.Long.fundAll
#check Rainbow.Long.force
#check Rainbow.fillOutside
#check Rainbow.Cascade.avoid
#check Rainbow.Cascade.payCore
#check Rainbow.clearing
#check Rainbow.deletionLeast
#check Rainbow.clearUpper
#check Rainbow.selectScale
#check Rainbow.simultaneous
#check Rainbow.windowLaw
#check Rainbow.splitPair
#check Rainbow.intervalLaw
#check Rainbow.criticalSplit
#check Rainbow.leastThreshold
#check Rainbow.upperThreshold
#check Rainbow.lowerThreshold
#check Rainbow.paired
#check Rainbow.everyDepth
#check Rainbow.strictSeparation
#check Rainbow.Cascade.vanishing

#print Rainbow.mass
#print Rainbow.Matches
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.ChainRate.loose
#print Rainbow.Long.Inside
#print Rainbow.Possible
#print Rainbow.deletion
#print Rainbow.threshold
#print Rainbow.Long.budget
#print Rainbow.Long.allowance
#print Rainbow.Long.scale
#print Rainbow.Long.amount
#print Rainbow.Long.coefficient
#print Rainbow.Long.factor
#print Rainbow.span
#print Rainbow.entry
#print Rainbow.loss
#print Rainbow.Cascade.power
#print Rainbow.Cascade.targets
#print Rainbow.Long.ReadyAt
#print Rainbow.Long.Port
#print Rainbow.Long.Short
#print Rainbow.Long.profile
#print Rainbow.Long.Profile.gate
#print Rainbow.Long.nearRaise
#print Rainbow.Long.blockRaise
#print Rainbow.Long.protectedIndices
#print Rainbow.Long.rowBound
#print Rainbow.Long.anchor
#print Rainbow.Long.matched
#print Rainbow.Long.conflict
#print Rainbow.Long.populations
#print Rainbow.Long.evenPop
#print Rainbow.Long.hierarchy
#print Rainbow.Long.fundAll
#print Rainbow.Long.force
#print Rainbow.fillOutside
#print Rainbow.Cascade.avoid
#print Rainbow.Cascade.payCore
#print Rainbow.clearing
#print Rainbow.deletionLeast
#print Rainbow.clearUpper
#print Rainbow.selectScale
#print Rainbow.simultaneous
#print Rainbow.windowLaw
#print Rainbow.splitPair
#print Rainbow.intervalLaw
#print Rainbow.criticalSplit
#print Rainbow.leastThreshold
#print Rainbow.upperThreshold
#print Rainbow.lowerThreshold
#print Rainbow.paired
#print Rainbow.everyDepth
#print Rainbow.strictSeparation
#print Rainbow.Cascade.vanishing

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
